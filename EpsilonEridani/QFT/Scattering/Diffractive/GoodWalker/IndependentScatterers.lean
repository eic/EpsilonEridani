/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import EpsilonEridani.Mathematics.MeasureTheory.Function.LpSeminorm.BasicExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.Bochner.BasicExtensions
import EpsilonEridani.Mathematics.MeasureTheory.Integral.PiExtensions
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Coherent and incoherent diffraction off a nucleus of independent nucleons

A nucleus of mass number `A` is modelled by `A` nucleons, labelled by a finite type `ι` with
`Fintype.card ι = A`, whose configurations are drawn independently. A nucleon configuration
records whatever the amplitude off one nucleon depends on: its transverse position relative to the
probe's impact parameter, and its internal state. Nucleon `i` has its own configuration measure
`μ i`, so that, for instance, protons and neutrons or nucleons in different shell-model orbitals
may be distributed differently. The nuclear configuration measure is the product `Measure.pi μ`,
and the Good–Walker cross sections of `EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker.Basic`
are taken against it. Identical nucleons, each drawn from one configuration measure `ν` on `Ω`,
are the special case `Measure.pi fun _ : ι ↦ ν`. Given the amplitude `a i` off nucleon `i` in a
fixed configuration (one amplitude `a : Ω → E` for identical nucleons), two nuclear amplitudes are
considered.

* **The impulse approximation** `ω ↦ ∑ i, a i (ω i)`: the nucleons scatter additively. The
  coherent cross section is the squared norm of the summed average nucleon amplitudes, and the
  incoherent cross section is the sum of the nucleon incoherent cross sections, because the
  variances of independent amplitudes add (`coherentCrossSection_pi_sum`,
  `incoherentCrossSection_pi_sum`, for non-identical nucleons). For identical nucleons the
  scaling with `A`, at fixed nucleon configuration measure `ν`, is exact: the coherent cross
  section is `A²` times that of one nucleon and the incoherent one is `A` times
  (`coherentCrossSection_pi_sum_eq_mul`, `incoherentCrossSection_pi_sum_eq_mul`).
* **The eikonal (Glauber) form** `ω ↦ 1 - ∏ i, (1 - a i (ω i))`, for real or complex amplitudes: the
  nucleon S-matrix elements `1 - a i` multiply. The cross sections are then known in closed form:
  the coherent one is `‖1 - ∏ i, ∫ (1 - a i) d(μ i)‖²` (`coherentCrossSection_pi_one_sub_prod`), and
  the incoherent one is `∏ i, T i - ∏ i, C i`, where `T i` and `C i` are the total diffractive
  and coherent cross sections of `1 - a i` (`incoherentCrossSection_pi_one_sub_prod`). For
  identical nucleons, write `s = 1 - a` for the nucleon S-matrix element: the coherent cross
  section is `‖1 - (∫ s dν)^A‖²` and the incoherent one is `(∫ ‖s‖² dν)^A - ‖∫ s dν‖^(2A)`
  (`coherentCrossSection_pi_one_sub_prod_eq_pow`, `incoherentCrossSection_pi_one_sub_prod_eq_pow`).
  Each is the single-nucleon cross section times an explicit multiplicity factor:
  `‖∑_{k<A} (∫ s dν)^k‖²` for the coherent one, and a homogeneous sum of `A` terms for the
  incoherent one (`coherentCrossSection_pi_one_sub_prod_eq_mul`,
  `incoherentCrossSection_pi_one_sub_prod_eq_mul`).

The two forms are compared under the unitarity bound `‖1 - a i‖ ≤ 1`: the probability
`‖1 - a i‖²` that the probe crosses nucleon `i` without interacting is at most one. Multiple
scattering can then only reduce the incoherent cross section below its impulse value, the sum of
the nucleon incoherent cross sections (`incoherentCrossSection_pi_one_sub_prod_le_sum`), and the
coherent cross section stays at most `(∑ i, ‖∫ a i d(μ i)‖)²`
(`coherentCrossSection_pi_one_sub_prod_le_sum`). Both follow from the telescoping bound on a
difference of products of unit-ball factors. For identical nucleons the coherent cross section is
thus at most `A²` times the nucleon's and the incoherent one at most `A` times, their impulse values
(`coherentCrossSection_pi_one_sub_prod_le`, `incoherentCrossSection_pi_one_sub_prod_le`).

The two agree in the **dilute limit** of weak nucleon amplitudes. For the amplitudes `r • a i`
with `r → 0`, the eikonal cross sections divided by `r²` tend to the impulse values
`‖∑ i, ∫ a i d(μ i)‖²` and `∑ i, incoherentCrossSection (μ i) (a i)`
(`tendsto_coherentCrossSection_pi_one_sub_prod_smul_div_sq_sum`,
`tendsto_incoherentCrossSection_pi_one_sub_prod_smul_div_sq_sum`); for identical nucleons these
are `A²` and `A` times the nucleon cross sections of `a`
(`tendsto_coherentCrossSection_pi_one_sub_prod_smul_div_sq`,
`tendsto_incoherentCrossSection_pi_one_sub_prod_smul_div_sq`). The `A²` scaling of coherent and
the `A` scaling of incoherent diffraction off a dilute nucleus are thereby theorems, and the
deviation from them is the explicit multiplicity factor.

## Main results

* `coherentCrossSection_pi_sum`, `incoherentCrossSection_pi_sum`: the impulse approximation for
  independent, not necessarily identical, nucleons; `coherentCrossSection_pi_sum_eq_mul`,
  `incoherentCrossSection_pi_sum_eq_mul`: its `A²` and `A` scalings for identical nucleons.
* `coherentCrossSection_pi_prod`, `totalDiffractiveCrossSection_pi_prod`,
  `incoherentCrossSection_pi_prod`: the cross sections of a product of independent nucleon
  factors, and their powers `..._eq_pow` for identical factors.
* `coherentCrossSection_pi_one_sub_prod`, `incoherentCrossSection_pi_one_sub_prod`: the eikonal
  cross sections in closed form; for identical nucleons their powers `..._eq_pow` and factorised
  forms `..._eq_mul`.
* `coherentCrossSection_pi_one_sub_prod_le_sum`, `incoherentCrossSection_pi_one_sub_prod_le_sum`:
  under unitarity, the eikonal cross sections are bounded, the incoherent one by its impulse value;
  `coherentCrossSection_pi_one_sub_prod_le`, `incoherentCrossSection_pi_one_sub_prod_le`: the
  bounds for identical nucleons, both by their impulse values.
* `tendsto_coherentCrossSection_pi_one_sub_prod_smul_div_sq_sum`,
  `tendsto_incoherentCrossSection_pi_one_sub_prod_smul_div_sq_sum`: the dilute limit; the
  versions without `_sum` specialise it to identical nucleons.

## References

* R. J. Glauber, *High-energy collision theory*, in Lectures in Theoretical Physics, vol. 1
  (Interscience, 1959), p. 315.
* H. Kowalski, T. Lappi and R. Venugopalan, *Nuclear enhancement of universal dynamics of high
  parton densities*, Phys. Rev. Lett. **100** (2008) 022303.
* H. Kowalski, T. Lappi, C. Marquet and R. Venugopalan, *Nuclear enhancement and suppression of
  diffractive structure functions at high energies*, Phys. Rev. C **78** (2008) 045201, §II.
* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [Fintype ι]

section Impulse

/-! ### The impulse approximation -/

variable {E : Type*} [NormedAddCommGroup E]

section Heterogeneous

variable {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)} {μ : (i : ι) → Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)] {a : (i : ι) → X i → E}

/-- In the impulse approximation, where the amplitude off a nucleus of independent nucleons is
the sum `∑ i, a i (ω i)` of the nucleon amplitudes, the coherent cross section is the squared norm
`‖∑ i, ∫ a i d(μ i)‖²` of the sum of the configuration-averaged nucleon amplitudes. The nucleon
`i` has its own configuration measure `μ i` and amplitude `a i`. -/
theorem coherentCrossSection_pi_sum [NormedSpace ℝ E] (ha : ∀ i, Integrable (a i) (μ i)) :
    coherentCrossSection (Measure.pi μ) (fun ω ↦ ∑ i, a i (ω i)) =
      ‖∑ i, ∫ x, a i x ∂(μ i)‖ ^ 2 := by
  rw [coherentCrossSection_def, integral_fintype_sum_eq_sum ha]

/-- In the impulse approximation, where the amplitude off a nucleus of independent nucleons is
the sum `∑ i, a i (ω i)` of the nucleon amplitudes, the incoherent cross section is the sum of
the incoherent cross sections off the separate nucleons: the variances of independent amplitudes
add. The nucleon `i` has its own configuration measure `μ i` and amplitude `a i`. -/
theorem incoherentCrossSection_pi_sum [InnerProductSpace ℝ E] [CompleteSpace E]
    (ha : ∀ i, MemLp (a i) 2 (μ i)) :
    incoherentCrossSection (Measure.pi μ) (fun ω ↦ ∑ i, a i (ω i)) =
      ∑ i, incoherentCrossSection (μ i) (a i) := by
  borelize E
  have hcoord : ∀ i, MemLp (fun ω : (i : ι) → X i ↦ a i (ω i)) 2 (Measure.pi μ) :=
    fun i ↦ (ha i).comp_measurePreserving (measurePreserving_eval _ i)
  have hint : ∀ i, Integrable (a i) (μ i) := fun i ↦ (ha i).integrable one_le_two
  -- The deviation of the nuclear amplitude is the sum of the nucleon deviations, which are
  -- centred, square-integrable and independent, so Bienaymé's identity applies.
  have hindep : iIndepFun (fun i (ω : (i : ι) → X i) ↦ a i (ω i) - ∫ x, a i x ∂(μ i))
      (Measure.pi μ) :=
    iIndepFun_pi (X := fun i x ↦ a i x - ∫ x, a i x ∂(μ i)) fun i ↦
      ((hint i).aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable
  rw [incoherentCrossSection_eq_integral_norm_sub_integral_sq
      (memLp_finsetSum _ fun i _ ↦ hcoord i), integral_fintype_sum_eq_sum hint]
  simp_rw [← sum_sub_distrib]
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun
    (X := fun i (ω : (i : ι) → X i) ↦ a i (ω i) - ∫ x, a i x ∂(μ i))
    (fun i _ ↦ (hcoord i).sub (memLp_const _)) (fun i _ ↦ ?_)
    (fun i _ j _ hij ↦ hindep.indepFun hij)]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [incoherentCrossSection_eq_integral_norm_sub_integral_sq (ha i)]
    exact integral_comp_eval
      (((hint i).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
  · rw [integral_sub_const_of_isProbabilityMeasure _ (integrable_comp_eval (hint i)),
      integral_comp_eval (hint i).aestronglyMeasurable, sub_self]

end Heterogeneous

variable [IsProbabilityMeasure ν] {a : Ω → E}

/-- In the impulse approximation, where the amplitude off a nucleus of identical independent
nucleons is the sum `∑ i, a (ω i)` of the nucleon amplitudes, the coherent cross section is `A²`
times the coherent cross section off one nucleon, for `A = Fintype.card ι` nucleons. -/
theorem coherentCrossSection_pi_sum_eq_mul [NormedSpace ℝ E] (ha : Integrable a ν) :
    coherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ ∑ i, a (ω i)) =
      (Fintype.card ι : ℝ) ^ 2 * coherentCrossSection ν a := by
  simp [coherentCrossSection_pi_sum (a := fun _ ↦ a) fun _ ↦ ha, coherentCrossSection_def,
    RCLike.norm_nsmul (K := ℝ), mul_pow]

/-- In the impulse approximation, where the amplitude off a nucleus of identical independent
nucleons is the sum `∑ i, a (ω i)` of the nucleon amplitudes, the incoherent cross section is `A`
times the incoherent cross section off one nucleon, for `A = Fintype.card ι` nucleons. -/
theorem incoherentCrossSection_pi_sum_eq_mul [InnerProductSpace ℝ E] [CompleteSpace E]
    (ha : MemLp a 2 ν) :
    incoherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ ∑ i, a (ω i)) =
      Fintype.card ι * incoherentCrossSection ν a := by
  rw [incoherentCrossSection_pi_sum (a := fun _ ↦ a) fun _ ↦ ha, sum_const, card_univ,
    nsmul_eq_mul]

end Impulse

section Product

/-! ### Products of independent nucleon factors -/

variable {𝕜 : Type*} [RCLike 𝕜]

section Heterogeneous

variable {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)} {μ : (i : ι) → Measure (X i)}
  [∀ i, SigmaFinite (μ i)] (s : (i : ι) → X i → 𝕜)

/-- The coherent cross section of a product `∏ i, s i (ω i)` of independent nucleon factors is
the product of the coherent cross sections of the factors. -/
theorem coherentCrossSection_pi_prod :
    coherentCrossSection (Measure.pi μ) (fun ω ↦ ∏ i, s i (ω i)) =
      ∏ i, coherentCrossSection (μ i) (s i) := by
  simp_rw [coherentCrossSection_def, integral_fintype_prod_eq_prod, norm_prod, prod_pow]

/-- The total diffractive cross section of a product `∏ i, s i (ω i)` of independent nucleon
factors is the product of the total diffractive cross sections of the factors. -/
theorem totalDiffractiveCrossSection_pi_prod :
    totalDiffractiveCrossSection (Measure.pi μ) (fun ω ↦ ∏ i, s i (ω i)) =
      ∏ i, totalDiffractiveCrossSection (μ i) (s i) := by
  simp_rw [totalDiffractiveCrossSection_def, norm_prod, ← prod_pow]
  exact integral_fintype_prod_eq_prod fun i x ↦ ‖s i x‖ ^ 2

/-- The incoherent cross section of a product `∏ i, s i (ω i)` of independent nucleon factors is
`∏ i, T i - ∏ i, C i`, where `T i` and `C i` are the total diffractive and coherent cross
sections of the factor `s i`. -/
theorem incoherentCrossSection_pi_prod :
    incoherentCrossSection (Measure.pi μ) (fun ω ↦ ∏ i, s i (ω i)) =
      ∏ i, totalDiffractiveCrossSection (μ i) (s i) -
        ∏ i, coherentCrossSection (μ i) (s i) := by
  rw [incoherentCrossSection_def, totalDiffractiveCrossSection_pi_prod,
    coherentCrossSection_pi_prod]

end Heterogeneous

variable [SigmaFinite ν] (s : Ω → 𝕜)

/-- The coherent cross section of a product `∏ i, s (ω i)` of identical independent nucleon
factors is the `A`-th power of the coherent cross section of one factor, for
`A = Fintype.card ι`. -/
theorem coherentCrossSection_pi_prod_eq_pow :
    coherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ ∏ i, s (ω i)) =
      coherentCrossSection ν s ^ Fintype.card ι := by
  rw [coherentCrossSection_pi_prod fun _ ↦ s, prod_const, card_univ]

/-- The total diffractive cross section of a product `∏ i, s (ω i)` of identical independent
nucleon factors is the `A`-th power of the total diffractive cross section of one factor, for
`A = Fintype.card ι`. -/
theorem totalDiffractiveCrossSection_pi_prod_eq_pow :
    totalDiffractiveCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ ∏ i, s (ω i)) =
      totalDiffractiveCrossSection ν s ^ Fintype.card ι := by
  rw [totalDiffractiveCrossSection_pi_prod fun _ ↦ s, prod_const, card_univ]

/-- The incoherent cross section of a product `∏ i, s (ω i)` of identical independent nucleon
factors is `T^A - C^A`, where `T` and `C` are the total diffractive and coherent cross sections
of one factor and `A = Fintype.card ι`. -/
theorem incoherentCrossSection_pi_prod_eq_pow :
    incoherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ ∏ i, s (ω i)) =
      totalDiffractiveCrossSection ν s ^ Fintype.card ι -
        coherentCrossSection ν s ^ Fintype.card ι := by
  rw [incoherentCrossSection_pi_prod fun _ ↦ s, prod_const, prod_const, card_univ]

end Product

section Eikonal

/-! ### The eikonal form -/

variable {𝕜 : Type*} [RCLike 𝕜]

section Heterogeneous

variable {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)} {μ : (i : ι) → Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)] {a : (i : ι) → X i → 𝕜}

/-- The coherent cross section of the eikonal amplitude `1 - ∏ i, (1 - a i (ω i))` off a nucleus
of independent nucleons is `‖1 - ∏ i, (1 - ∫ a i d(μ i))‖²`. The nucleon `i` has its own
configuration measure `μ i` and amplitude `a i`. -/
theorem coherentCrossSection_pi_one_sub_prod (ha : ∀ i, Integrable (a i) (μ i)) :
    coherentCrossSection (Measure.pi μ) (fun ω ↦ 1 - ∏ i, (1 - a i (ω i))) =
      ‖1 - ∏ i, (1 - ∫ x, a i x ∂(μ i))‖ ^ 2 := by
  rw [coherentCrossSection_const_sub
      (Integrable.fintype_prod_dep (f := fun i x ↦ 1 - a i x) fun i ↦
        (integrable_const 1).sub (ha i)) 1,
    integral_fintype_prod_eq_prod fun i x ↦ 1 - a i x,
    prod_congr rfl fun i _ ↦ by rw [integral_const_sub_of_isProbabilityMeasure 1 (ha i)]]

/-- The incoherent cross section of the eikonal amplitude `1 - ∏ i, (1 - a i (ω i))` off a
nucleus of independent nucleons is `∏ i, T i - ∏ i, C i`, where `T i` and `C i` are the total
diffractive and coherent cross sections of the S-matrix element `1 - a i` of nucleon `i`, with its
own configuration measure `μ i`. -/
theorem incoherentCrossSection_pi_one_sub_prod (ha : ∀ i, MemLp (a i) 2 (μ i)) :
    incoherentCrossSection (Measure.pi μ) (fun ω ↦ 1 - ∏ i, (1 - a i (ω i))) =
      ∏ i, totalDiffractiveCrossSection (μ i) (fun x ↦ 1 - a i x) -
        ∏ i, coherentCrossSection (μ i) (fun x ↦ 1 - a i x) := by
  rw [incoherentCrossSection_const_sub
    (TauCeti.memLp_pi_prod (f := fun i x ↦ 1 - a i x) fun i ↦ (memLp_const 1).sub (ha i))]
  exact incoherentCrossSection_pi_prod fun i x ↦ 1 - a i x

/-- **Multiple scattering bounds coherent diffraction.** If each nucleon S-matrix element obeys
the unitarity bound `‖1 - a i‖ ≤ 1`, the coherent cross section of the eikonal amplitude off a
nucleus of independent nucleons is at most `(∑ i, ‖∫ a i d(μ i)‖)²`, the square of the sum of the
nucleon coherent amplitudes' norms. The nucleon `i` has its own configuration measure `μ i` and
amplitude `a i`. -/
theorem coherentCrossSection_pi_one_sub_prod_le_sum
    (ha : ∀ i, AEStronglyMeasurable (a i) (μ i)) (hunit : ∀ i, ∀ᵐ x ∂μ i, ‖1 - a i x‖ ≤ 1) :
    coherentCrossSection (Measure.pi μ) (fun ω ↦ 1 - ∏ i, (1 - a i (ω i))) ≤
      (∑ i, ‖∫ x, a i x ∂(μ i)‖) ^ 2 := by
  have hint : ∀ i, Integrable (a i) (μ i) := fun i ↦
    memLp_one_iff_integrable.1 (.of_bound_const_sub (ha i) 1 1 (hunit i))
  -- Each averaged S-matrix element `1 - ∫ a i d(μ i) = ∫ (1 - a i) d(μ i)` has norm at most one.
  have hz : ∀ i, ‖1 - ∫ x, a i x ∂(μ i)‖ ≤ 1 := fun i ↦ by
    have h := norm_integral_le_of_norm_le_const (hunit i)
    rwa [integral_const_sub_of_isProbabilityMeasure 1 (hint i), probReal_univ, mul_one] at h
  rw [coherentCrossSection_pi_one_sub_prod hint]
  gcongr
  -- The telescoping bound `‖∏ 1 - ∏ z i‖ ≤ ∑ ‖1 - z i‖` for factors in the closed unit ball.
  calc ‖1 - ∏ i, (1 - ∫ x, a i x ∂(μ i))‖
      = ‖∏ _i : ι, (1 : 𝕜) - ∏ i, (1 - ∫ x, a i x ∂(μ i))‖ := by rw [prod_const_one]
    _ ≤ ∑ i, ‖1 - (1 - ∫ x, a i x ∂(μ i))‖ :=
        TauCeti.norm_prod_sub_prod_le_sum_norm_sub _ (fun _ _ ↦ norm_one.le) fun i _ ↦ hz i
    _ = ∑ i, ‖∫ x, a i x ∂(μ i)‖ := by simp_rw [sub_sub_cancel]

/-- **Multiple scattering reduces incoherent diffraction.** If each nucleon S-matrix element obeys
the unitarity bound `‖1 - a i‖ ≤ 1`, the incoherent cross section of the eikonal amplitude off a
nucleus of independent nucleons is at most the sum of the incoherent cross sections off the
separate nucleons, its value in the impulse approximation (`incoherentCrossSection_pi_sum`). The
nucleon `i` has its own configuration measure `μ i` and amplitude `a i`. -/
theorem incoherentCrossSection_pi_one_sub_prod_le_sum
    (ha : ∀ i, AEStronglyMeasurable (a i) (μ i)) (hunit : ∀ i, ∀ᵐ x ∂μ i, ‖1 - a i x‖ ≤ 1) :
    incoherentCrossSection (Measure.pi μ) (fun ω ↦ 1 - ∏ i, (1 - a i (ω i))) ≤
      ∑ i, incoherentCrossSection (μ i) (a i) := by
  have ha2 : ∀ i, MemLp (a i) 2 (μ i) := fun i ↦
    .of_bound_const_sub (ha i) 1 1 (hunit i)
  set T := fun i ↦ totalDiffractiveCrossSection (μ i) (fun x ↦ 1 - a i x)
  set C := fun i ↦ coherentCrossSection (μ i) (fun x ↦ 1 - a i x)
  have hT : ∀ i, T i ≤ 1 := fun i ↦
    (totalDiffractiveCrossSection_le_sq_of_norm_le (hunit i)).trans_eq (one_pow 2)
  have hC : ∀ i, 0 ≤ C i := fun i ↦ coherentCrossSection_nonneg _ _
  have hCT : ∀ i, C i ≤ T i := fun i ↦
    coherentCrossSection_le_totalDiffractiveCrossSection ((memLp_const 1).sub (ha2 i))
  -- `T i - C i` is the incoherent cross section of `1 - a i`, which is that of `a i`.
  have hI : ∀ i, incoherentCrossSection (μ i) (a i) = T i - C i := fun i ↦ by
    rw [← incoherentCrossSection_const_sub (ha2 i) 1, incoherentCrossSection_def]
  -- The telescoping bound `|∏ T - ∏ C| ≤ ∑ |T i - C i|` for factors in `[-1, 1]`.
  rw [incoherentCrossSection_pi_one_sub_prod ha2]
  calc ∏ i, T i - ∏ i, C i ≤ |∏ i, T i - ∏ i, C i| := le_abs_self _
    _ ≤ ∑ i, |T i - C i| := TauCeti.abs_prod_sub_prod_le_sum_abs_sub _
        (fun i _ ↦ abs_le.2 ⟨by linarith [hC i, hCT i], hT i⟩)
        (fun i _ ↦ abs_le.2 ⟨by linarith [hC i], (hCT i).trans (hT i)⟩)
    _ = ∑ i, incoherentCrossSection (μ i) (a i) :=
        sum_congr rfl fun i _ ↦ by rw [hI, abs_of_nonneg (sub_nonneg.2 (hCT i))]

/-- **The dilute limit of coherent diffraction.** For the nucleon amplitudes `r • a i` with
`r → 0`, the coherent cross section of the eikonal amplitude off a nucleus of independent
nucleons, divided by `r²`, tends to `‖∑ i, ∫ a i d(μ i)‖²`, its value in the impulse approximation
(`coherentCrossSection_pi_sum`). The nucleon `i` has its own configuration measure `μ i` and
amplitude `a i`. -/
theorem tendsto_coherentCrossSection_pi_one_sub_prod_smul_div_sq_sum
    (ha : ∀ i, Integrable (a i) (μ i)) :
    Tendsto (fun r : ℝ ↦ coherentCrossSection (Measure.pi μ)
        (fun ω ↦ 1 - ∏ i, (1 - r • a i (ω i))) / r ^ 2) (𝓝[≠] 0)
      (𝓝 (‖∑ i, ∫ x, a i x ∂(μ i)‖ ^ 2)) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  set m := fun i ↦ ∫ x, a i x ∂(μ i)
  -- `1 - ∏ i, (1 - r • m i) = r • G r`, expanding the product along an ordering of the nucleons.
  set G : ℝ → 𝕜 := fun r ↦ ∑ i, m i * ∏ j with j < i, (1 - r • m j)
  have hG : Continuous fun r ↦ ‖G r‖ ^ 2 := by fun_prop
  have hG0 : ‖G 0‖ ^ 2 = ‖∑ i, m i‖ ^ 2 := by simp [G]
  have hfac : ∀ r : ℝ, 1 - ∏ i, (1 - r • m i) = r • G r := fun r ↦ by
    rw [prod_one_sub_ordered, sub_sub_cancel, smul_sum]
    simp_rw [smul_mul_assoc]
  have key : ∀ r : ℝ, r ≠ 0 → ‖G r‖ ^ 2 = coherentCrossSection (Measure.pi μ)
      (fun ω ↦ 1 - ∏ i, (1 - r • a i (ω i))) / r ^ 2 := by
    intro r hr
    rw [coherentCrossSection_pi_one_sub_prod (a := fun i x ↦ r • a i x) fun i ↦ (ha i).smul r]
    simp_rw [integral_smul]
    rw [hfac, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  rw [← hG0]
  exact (tendsto_nhdsWithin_of_tendsto_nhds (hG.tendsto 0)).congr'
    (eventually_nhdsWithin_of_forall key)

/-- **The dilute limit of incoherent diffraction.** For the nucleon amplitudes `r • a i` with
`r → 0`, the incoherent cross section of the eikonal amplitude off a nucleus of independent
nucleons, divided by `r²`, tends to the sum of the incoherent cross sections of `a i` off the
separate nucleons, its value in the impulse approximation (`incoherentCrossSection_pi_sum`). The
nucleon `i` has its own configuration measure `μ i` and amplitude `a i`. -/
theorem tendsto_incoherentCrossSection_pi_one_sub_prod_smul_div_sq_sum
    (ha : ∀ i, MemLp (a i) 2 (μ i)) :
    Tendsto (fun r : ℝ ↦ incoherentCrossSection (Measure.pi μ)
        (fun ω ↦ 1 - ∏ i, (1 - r • a i (ω i))) / r ^ 2) (𝓝[≠] 0)
      (𝓝 (∑ i, incoherentCrossSection (μ i) (a i))) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  set I := fun i ↦ incoherentCrossSection (μ i) (a i)
  -- The coherent cross sections of the S-matrix elements `1 - r • a i`; their total diffractive
  -- ones exceed them by `r² * I i`.
  set C : ι → ℝ → ℝ := fun i r ↦ ‖1 - r • ∫ x, a i x ∂(μ i)‖ ^ 2
  -- Expanding `∏ (C + r² I)` along an ordering of the nucleons, `∏ (C + r² I) - ∏ C = r² * G r`.
  set G : ℝ → ℝ := fun r ↦
    ∑ i, I i * (∏ j with j < i, (C j r + r ^ 2 * I j)) * ∏ j with i < j, C j r
  have hG : Continuous G := by fun_prop
  have hG0 : G 0 = ∑ i, I i := by simp [G, C]
  have key : ∀ r : ℝ, r ≠ 0 → G r = incoherentCrossSection (Measure.pi μ)
      (fun ω ↦ 1 - ∏ i, (1 - r • a i (ω i))) / r ^ 2 := by
    intro r hr
    have hra : ∀ i, MemLp (fun x ↦ r • a i x) 2 (μ i) := fun i ↦ (ha i).const_smul r
    have hcoh : ∀ i, coherentCrossSection (μ i) (fun x ↦ 1 - r • a i x) = C i r := fun i ↦ by
      rw [coherentCrossSection_const_sub ((hra i).integrable one_le_two) 1, integral_smul]
    have htot : ∀ i, totalDiffractiveCrossSection (μ i) (fun x ↦ 1 - r • a i x) =
        C i r + r ^ 2 * I i := fun i ↦ by
      rw [← coherentCrossSection_add_incoherentCrossSection, hcoh,
        incoherentCrossSection_const_sub (hra i), incoherentCrossSection_smul, Real.norm_eq_abs,
        sq_abs]
    rw [incoherentCrossSection_pi_one_sub_prod (a := fun i x ↦ r • a i x) hra,
      prod_congr rfl fun i _ ↦ htot i, prod_congr rfl fun i _ ↦ hcoh i, prod_add_ordered,
      add_sub_cancel_left, eq_div_iff (pow_ne_zero 2 hr), sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [← hG0]
  exact (tendsto_nhdsWithin_of_tendsto_nhds (hG.tendsto 0)).congr'
    (eventually_nhdsWithin_of_forall key)

end Heterogeneous

variable [IsProbabilityMeasure ν] {a : Ω → 𝕜}

/-- The coherent cross section of the eikonal amplitude `1 - ∏ i, (1 - a (ω i))` off a nucleus of
`A = Fintype.card ι` identical independent nucleons is `‖1 - (1 - ∫ a dν)^A‖²`. -/
theorem coherentCrossSection_pi_one_sub_prod_eq_pow (ha : Integrable a ν) :
    coherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ 1 - ∏ i, (1 - a (ω i))) =
      ‖1 - (1 - ∫ x, a x ∂ν) ^ Fintype.card ι‖ ^ 2 := by
  rw [coherentCrossSection_pi_one_sub_prod (a := fun _ ↦ a) fun _ ↦ ha, prod_const, card_univ]

/-- The coherent cross section of the eikonal amplitude off a nucleus of `A = Fintype.card ι`
identical independent nucleons is the coherent cross section off one nucleon times the
multiplicity factor `‖∑_{k<A} (1 - ∫ a dν)^k‖²`. -/
theorem coherentCrossSection_pi_one_sub_prod_eq_mul (ha : Integrable a ν) :
    coherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ 1 - ∏ i, (1 - a (ω i))) =
      coherentCrossSection ν a *
        ‖∑ k ∈ range (Fintype.card ι), (1 - ∫ x, a x ∂ν) ^ k‖ ^ 2 := by
  -- The geometric-sum factorisation `1 - z^A = (1 - z) ∑_{k<A} z^k`, at `z = 1 - ∫ a dν`.
  have hgeom : 1 - (1 - ∫ x, a x ∂ν) ^ Fintype.card ι =
      (∫ x, a x ∂ν) * ∑ k ∈ range (Fintype.card ι), (1 - ∫ x, a x ∂ν) ^ k := by
    rw [← mul_neg_geom_sum, sub_sub_cancel]
  simp [coherentCrossSection_pi_one_sub_prod_eq_pow ha, hgeom, mul_pow, coherentCrossSection_def]

/-- The incoherent cross section of the eikonal amplitude `1 - ∏ i, (1 - a (ω i))` off a nucleus
of `A = Fintype.card ι` identical independent nucleons is `T^A - C^A`, where `T` and `C` are the
total diffractive and coherent cross sections of the nucleon S-matrix element `1 - a`. -/
theorem incoherentCrossSection_pi_one_sub_prod_eq_pow (ha : MemLp a 2 ν) :
    incoherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ 1 - ∏ i, (1 - a (ω i))) =
      totalDiffractiveCrossSection ν (fun x ↦ 1 - a x) ^ Fintype.card ι -
        coherentCrossSection ν (fun x ↦ 1 - a x) ^ Fintype.card ι := by
  rw [incoherentCrossSection_pi_one_sub_prod (a := fun _ ↦ a) fun _ ↦ ha, prod_const, prod_const,
    card_univ]

/-- The incoherent cross section of the eikonal amplitude off a nucleus of `A = Fintype.card ι`
identical independent nucleons is the incoherent cross section off one nucleon times the
multiplicity factor `∑_{k<A} T^k C^(A-1-k)`, where `T` and `C` are the total diffractive and
coherent cross sections of the nucleon S-matrix element `1 - a`. -/
theorem incoherentCrossSection_pi_one_sub_prod_eq_mul (ha : MemLp a 2 ν) :
    incoherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ 1 - ∏ i, (1 - a (ω i))) =
      incoherentCrossSection ν a *
        ∑ k ∈ range (Fintype.card ι),
          totalDiffractiveCrossSection ν (fun x ↦ 1 - a x) ^ k *
            coherentCrossSection ν (fun x ↦ 1 - a x) ^ (Fintype.card ι - 1 - k) := by
  rw [incoherentCrossSection_pi_one_sub_prod_eq_pow ha, ← geom_sum₂_mul, mul_comm,
    ← incoherentCrossSection_const_sub ha 1, incoherentCrossSection_def]

/-- **Multiple scattering reduces coherent diffraction.** If the nucleon S-matrix element obeys
the unitarity bound `‖1 - a‖ ≤ 1`, the coherent cross section of the eikonal amplitude off a
nucleus of `A = Fintype.card ι` identical independent nucleons is at most `A²` times the coherent
cross section off one nucleon, its value in the impulse approximation
(`coherentCrossSection_pi_sum_eq_mul`). -/
theorem coherentCrossSection_pi_one_sub_prod_le (ha : AEStronglyMeasurable a ν)
    (hunit : ∀ᵐ x ∂ν, ‖1 - a x‖ ≤ 1) :
    coherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ 1 - ∏ i, (1 - a (ω i))) ≤
      (Fintype.card ι : ℝ) ^ 2 * coherentCrossSection ν a := by
  have h := coherentCrossSection_pi_one_sub_prod_le_sum (ι := ι) (μ := fun _ ↦ ν)
    (a := fun _ ↦ a) (fun _ ↦ ha) fun _ ↦ hunit
  rwa [sum_const, card_univ, nsmul_eq_mul, mul_pow, ← coherentCrossSection_def] at h

/-- **Multiple scattering reduces incoherent diffraction.** If the nucleon S-matrix element obeys
the unitarity bound `‖1 - a‖ ≤ 1`, the incoherent cross section of the eikonal amplitude off a
nucleus of `A = Fintype.card ι` identical independent nucleons is at most `A` times the
incoherent cross section off one nucleon, its value in the impulse approximation
(`incoherentCrossSection_pi_sum_eq_mul`). -/
theorem incoherentCrossSection_pi_one_sub_prod_le (ha : AEStronglyMeasurable a ν)
    (hunit : ∀ᵐ x ∂ν, ‖1 - a x‖ ≤ 1) :
    incoherentCrossSection (Measure.pi fun _ : ι ↦ ν) (fun ω ↦ 1 - ∏ i, (1 - a (ω i))) ≤
      Fintype.card ι * incoherentCrossSection ν a := by
  have h := incoherentCrossSection_pi_one_sub_prod_le_sum (ι := ι) (μ := fun _ ↦ ν)
    (a := fun _ ↦ a) (fun _ ↦ ha) fun _ ↦ hunit
  rwa [sum_const, card_univ, nsmul_eq_mul] at h

/-- **The dilute limit of coherent diffraction.** For the nucleon amplitude `r • a` with `r → 0`,
the coherent cross section of the eikonal amplitude off a nucleus of `A = Fintype.card ι`
identical independent nucleons, divided by `r²`, tends to `A²` times the coherent cross section of
`a` off one nucleon: the eikonal form reduces to the impulse approximation. -/
theorem tendsto_coherentCrossSection_pi_one_sub_prod_smul_div_sq (ha : Integrable a ν) :
    Tendsto (fun r : ℝ ↦ coherentCrossSection (Measure.pi fun _ : ι ↦ ν)
        (fun ω ↦ 1 - ∏ i, (1 - r • a (ω i))) / r ^ 2) (𝓝[≠] 0)
      (𝓝 ((Fintype.card ι : ℝ) ^ 2 * coherentCrossSection ν a)) := by
  rw [← coherentCrossSection_pi_sum_eq_mul ha, coherentCrossSection_pi_sum (a := fun _ ↦ a)
    fun _ ↦ ha]
  exact tendsto_coherentCrossSection_pi_one_sub_prod_smul_div_sq_sum (ι := ι) (μ := fun _ ↦ ν)
    (a := fun _ ↦ a) fun _ ↦ ha

/-- **The dilute limit of incoherent diffraction.** For the nucleon amplitude `r • a` with
`r → 0`, the incoherent cross section of the eikonal amplitude off a nucleus of
`A = Fintype.card ι` identical independent nucleons, divided by `r²`, tends to `A` times the
incoherent cross section of `a` off one nucleon: the eikonal form reduces to the impulse
approximation. -/
theorem tendsto_incoherentCrossSection_pi_one_sub_prod_smul_div_sq (ha : MemLp a 2 ν) :
    Tendsto (fun r : ℝ ↦ incoherentCrossSection (Measure.pi fun _ : ι ↦ ν)
        (fun ω ↦ 1 - ∏ i, (1 - r • a (ω i))) / r ^ 2) (𝓝[≠] 0)
      (𝓝 (Fintype.card ι * incoherentCrossSection ν a)) := by
  have h := tendsto_incoherentCrossSection_pi_one_sub_prod_smul_div_sq_sum (ι := ι)
    (μ := fun _ ↦ ν) (a := fun _ ↦ a) fun _ ↦ ha
  rwa [sum_const, card_univ, nsmul_eq_mul] at h

end Eikonal

end EpsilonEridani.QFT.Scattering.Diffractive.GoodWalker
