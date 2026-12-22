/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.NumberSumRule
public import EpsilonEridani.QFT.Factorization.Convolution.Weighted

/-!
# Nucleon light-cone momentum distributions and nuclear convolution

In the nucleon convolution model a nucleon carries light-cone momentum fraction `y` relative to
`P_A / A`, and the parton it contains carries fraction `x / y` relative to that nucleon.
The nucleon momentum density `φ_A` is probability normalised on `(0, A]`. Its first moment equals
one only if nucleons carry all the nuclear momentum. Convolving an isospin-appropriate free
nucleon PDF with this density is a model of the nuclear PDF; the convolution representation is
an explicit hypothesis on the nuclear PDF.

The rescaled density `A φ_A(A u)` is a probability density in the unit-interval variable
`u = y / A`. This allows the use of `Convolution.mellinConv`, the unit-interval collinear
convolution, for nuclei of arbitrary mass number. The natural moments of the nuclear convolution
factorise into the moments of the nucleon momentum density and those of the free PDF, by
`mellinDis_mellinConv`. Weighted almost-everywhere additivity (`mellinConv_add_right_ae`) also
allows the valence moment to be preserved when the quark and antiquark densities individually
have convergent momentum moments and their difference has a convergent number moment.
Only the restriction of the free PDF to `(0, 1]` enters this model. The distribution is a
function density, so a nucleon at exactly `y = 1` represented by a Dirac mass is outside this
representation.

## References

* L. L. Frankfurt and M. I. Strikman, *Hard nuclear processes and microscopic nuclear structure*,
  Phys. Rept. **160** (1988) 235.
* S. A. Kulagin and R. Petti, *Global study of nuclear structure functions*,
  Nucl. Phys. A **765** (2006) 126.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open Nuclei MeasureTheory Set
open QFT.Factorization.Convolution

/-- The probability density of the nucleon light-cone momentum fraction relative to `P_A / A`,
with support `(0, A]` and unit integral. The momentum normalisation is a separate hypothesis. -/
@[ext]
structure NucleonMomentumDistribution (nuc : Nucleus) where
  /-- The nucleon light-cone momentum density. -/
  density : ℝ → ℝ
  /-- The probability density is non-negative. -/
  density_nonneg : ∀ y, 0 ≤ density y
  /-- The density vanishes outside the nuclear support. -/
  density_eq_zero_of_notMem : ∀ y, y ∉ Ioc (0 : ℝ) nuc.massNumber → density y = 0
  /-- The density has unit total probability. -/
  integral_density : ∫ y in (0 : ℝ)..nuc.massNumber, density y = 1

namespace NucleonMomentumDistribution

variable {nuc : Nucleus} (φ : NucleonMomentumDistribution nuc)

attribute [simp] integral_density

/-- The probability density is integrable on the nuclear interval. -/
theorem intervalIntegrable_density : IntervalIntegrable φ.density volume 0 nuc.massNumber :=
  intervalIntegral.intervalIntegrable_of_integral_ne_zero (by simp)

/-- The hypothesis that all nuclear light-cone momentum is carried by nucleons. -/
def NucleonsCarryAllMomentum : Prop :=
  ∫ y in (0 : ℝ)..nuc.massNumber, y * φ.density y = 1

lemma nucleonsCarryAllMomentum_iff : φ.NucleonsCarryAllMomentum ↔
    ∫ y in (0 : ℝ)..nuc.massNumber, y * φ.density y = 1 := Iff.rfl

/-- The light-cone momentum probability density in the variable `u = y / A`. -/
def unitDensity (u : ℝ) : ℝ := nuc.massNumber * φ.density (nuc.massNumber * u)

@[simp]
lemma unitDensity_apply (u : ℝ) :
    φ.unitDensity u = nuc.massNumber * φ.density (nuc.massNumber * u) := (rfl)

/-- The rescaling preserves non-negativity of the probability density. -/
lemma unitDensity_nonneg (u : ℝ) : 0 ≤ φ.unitDensity u := by
  rw [unitDensity_apply]
  positivity [φ.density_nonneg (nuc.massNumber * u)]

/-- The rescaled probability density vanishes outside `(0, 1]`. -/
lemma unitDensity_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Ioc (0 : ℝ) 1) : φ.unitDensity u = 0 := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  rw [unitDensity_apply, φ.density_eq_zero_of_notMem _ (by
    simpa only [mem_Ioc, mul_pos_iff_of_pos_left hA, mul_le_iff_le_one_right hA] using hu),
    mul_zero]

/-- Transport an arbitrary weight to the nuclear interval using `y = A u`. -/
theorem integral_mul_unitDensity (w : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, w (nuc.massNumber * u) * φ.unitDensity u =
      ∫ y in (0 : ℝ)..nuc.massNumber, w y * φ.density y := by
  simp only [unitDensity_apply, mul_left_comm (w _) (nuc.massNumber : ℝ),
    intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (fun y => w y * φ.density y)
      (a := 0) (b := 1) (nuc.massNumber : ℝ)

/-- The rescaled probability density has unit integral. -/
theorem integral_unitDensity : ∫ u in (0 : ℝ)..1, φ.unitDensity u = 1 := by
  calc
    _ = ∫ y in (0 : ℝ)..nuc.massNumber, φ.density y := by
      simpa only [one_mul] using φ.integral_mul_unitDensity (fun _ => 1)
    _ = 1 := φ.integral_density

/-- The rescaled density has finite natural moments at every order. -/
theorem mellinDisConvergent_unitDensity (n : ℕ) :
    MellinDisConvergent φ.unitDensity ((n : ℂ) + 1) := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := nuc.cast_massNumber_pos.ne'
  have h := φ.intervalIntegrable_density.comp_mul_left (c := (nuc.massNumber : ℝ))
  have hi : IntervalIntegrable φ.unitDensity volume 0 1 := by
    rw [funext φ.unitDensity_apply]
    simpa only [zero_div, div_self hA] using h.const_mul (nuc.massNumber : ℝ)
  rw [mellinDisConvergent_iff_integrableOn_rpow_mul]
  simpa only [Complex.add_re, Complex.natCast_re, Complex.one_re, add_sub_cancel_right,
    Real.rpow_natCast, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    using hi.continuousOn_mul (continuous_pow n).continuousOn

/-- Natural moments in the two momentum variables differ by the corresponding power of `A`. -/
theorem pow_mul_integral_pow_mul_unitDensity (n : ℕ) :
    (nuc.massNumber : ℝ) ^ n * (∫ u in (0 : ℝ)..1, u ^ n * φ.unitDensity u) =
      ∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y := by
  rw [← intervalIntegral.integral_const_mul]
  simpa only [mul_pow, mul_assoc] using φ.integral_mul_unitDensity (· ^ n)

variable {Flavor : Type}

/-- The nuclear PDF predicted by convolution with the free-nucleon PDF `fN`. In the per-nucleus
variable `x_A = x / A`, the probability convolution is multiplied by `A` to count nucleons. -/
def convolve (fN : Pdf Flavor) : NuclearPdf nuc Flavor :=
  NuclearPdf.ofPerNucleus nuc (fun i xA Q2 => nuc.massNumber *
    mellinConv φ.unitDensity (fun z => fN i z Q2) xA) (fun i xA Q2 hx => by
      rw [mellinConv_apply_eq_zero_of_notMem _ _ hx, mul_zero])

/-- Convolution in the per-nucleus convention, using the rescaled momentum density. -/
lemma convolve_perNucleus (fN : Pdf Flavor) (i : Flavor) (xA Q2 : ℝ) :
    (φ.convolve fN).perNucleus i xA Q2 =
      nuc.massNumber * mellinConv φ.unitDensity (fun z => fN i z Q2) xA := by
  rw [convolve, NuclearPdf.perNucleus_ofPerNucleus]

/-- Convolution in the per-nucleon convention, using the rescaled momentum density. -/
lemma convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) :
    (φ.convolve fN).perNucleon i x Q2 =
      mellinConv φ.unitDensity (fun z => fN i z Q2) (x / nuc.massNumber) / nuc.massNumber := by
  rw [NuclearPdf.perNucleon_eq_perNucleus_div, convolve_perNucleus]
  have hA : (nuc.massNumber : ℝ) ≠ 0 := nuc.cast_massNumber_pos.ne'
  field_simp

/-- A non-negative free-nucleon PDF yields a non-negative nuclear PDF in the convolution model. -/
theorem convolve_perNucleon_nonneg (fN : Pdf Flavor) (i : Flavor) (x Q2 : ℝ)
    (hf : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i z Q2) :
    0 ≤ (φ.convolve fN).perNucleon i x Q2 := by
  rw [convolve_perNucleon]
  exact div_nonneg (mellinConv_apply_nonneg (fun z _ => φ.unitDensity_nonneg z) hf _)
    nuc.cast_massNumber_pos.le

/-- An absolutely integrable free density yields an integrable per-nucleon convolution. -/
theorem intervalIntegrable_convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 1) :
    IntervalIntegrable (fun x => (φ.convolve fN).perNucleon i x Q2) volume 0 nuc.massNumber := by
  have hφ : MellinDisConvergent φ.unitDensity 1 := by
    simpa using φ.mellinDisConvergent_unitDensity 0
  have hm := hφ.mellinConv hf
  have hi : IntervalIntegrable (mellinConv φ.unitDensity (fun z => fN i z Q2)) volume 0 1 := by
    simpa only [mellinDisConvergent_iff_integrableOn_rpow_mul, Complex.one_re, sub_self,
      Real.rpow_zero, one_mul, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] using hm
  have hper : IntervalIntegrable (fun xA => (φ.convolve fN).perNucleus i xA Q2) volume 0 1 := by
    simpa only [convolve_perNucleus] using hi.const_mul (nuc.massNumber : ℝ)
  simpa only [mul_zero, mul_one] using
    ((φ.convolve fN).intervalIntegrable_perNucleus_iff i Q2 0 1).1 hper

/-- The nucleon convolution on the full nuclear support, `∫_x^A φ_A(y) f_N(x/y) dy/y`. -/
theorem convolve_perNucleon_eq_integral (fN : Pdf Flavor) (i : Flavor) {x : ℝ} (Q2 : ℝ)
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) :
    (φ.convolve fN).perNucleon i x Q2 =
      ∫ y in x..nuc.massNumber, φ.density y * fN i (x / y) Q2 / y := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have hxA : x / nuc.massNumber ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hx.1 hA, (div_le_one hA).2 hx.2⟩
  rw [convolve_perNucleon, mellinConv_apply_of_mem _ _ hxA, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hxA.2, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  calc
    _ = ∫ u in x / nuc.massNumber..1, nuc.massNumber *
          (φ.density (nuc.massNumber * u) * fN i (x / (nuc.massNumber * u)) Q2 /
            (nuc.massNumber * u)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : 0 < u := hxA.1.trans_le ((uIcc_of_le hxA.2 ▸ hu).1)
      dsimp only
      rw [unitDensity_apply, div_div]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      simpa only [smul_eq_mul, mul_div_cancel₀ _ hA.ne', mul_one] using
        intervalIntegral.smul_integral_comp_mul_left (fun y => φ.density y * fN i (x / y) Q2 / y)
          (a := x / nuc.massNumber) (b := 1) (nuc.massNumber : ℝ)

/-- Natural moments of the nuclear convolution factorise into the nucleon momentum moment
and the free PDF moment. The free PDF must have an absolutely convergent moment of that order. -/
theorem integral_pow_mul_convolve (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    ∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * (φ.convolve fN).perNucleon i x Q2 =
      (∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y) * mellinMoment fN n i Q2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := nuc.cast_massNumber_pos.ne'
  have h := mellinDis_mellinConv (φ.mellinDisConvergent_unitDensity n) hf
  rw [mellinDis_natCast_add_one_eq_ofReal, mellinDis_natCast_add_one_eq_ofReal,
    mellinDis_eq_mellinMoment fN] at h
  have hm : (∫ x in Ioc (0 : ℝ) 1, x ^ n *
        mellinConv φ.unitDensity (fun z => fN i z Q2) x) =
      (∫ u in Ioc (0 : ℝ) 1, u ^ n * φ.unitDensity u) * mellinMoment fN n i Q2 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_mul] using h)
  have hn := (φ.convolve fN).pow_mul_mellinMoment_perNucleus n i Q2
  rw [mellinMoment_eq_intervalIntegral] at hn
  simp only [convolve_perNucleus, mul_left_comm (_ ^ n) (nuc.massNumber : ℝ),
    intervalIntegral.integral_of_le zero_le_one, integral_const_mul] at hn
  rw [hm, ← intervalIntegral.integral_of_le zero_le_one] at hn
  rw [← mul_assoc ((nuc.massNumber : ℝ) ^ n), φ.pow_mul_integral_pow_mul_unitDensity] at hn
  exact mul_left_cancel₀ hA hn.symm

end NucleonMomentumDistribution

namespace NuclearPdf

variable {nuc : Nucleus} {Flavor : Type} (f : NuclearPdf nuc Flavor)

/-- The nucleon convolution representation, with the free-nucleon reference `fN` explicit.
This is a model assumption on the nuclear PDF. -/
def ConvolutionRepresentation (φ : NucleonMomentumDistribution nuc) (fN : Pdf Flavor) : Prop :=
  f = φ.convolve fN

lemma convolutionRepresentation_iff (φ : NucleonMomentumDistribution nuc) (fN : Pdf Flavor) :
    f.ConvolutionRepresentation φ fN ↔ f = φ.convolve fN := Iff.rfl

@[simp]
theorem convolutionRepresentation_convolve (φ : NucleonMomentumDistribution nuc) (fN : Pdf Flavor) :
    (φ.convolve fN).ConvolutionRepresentation φ fN :=
  (convolutionRepresentation_iff _ _ _).2 rfl

/-- The convolution representation is equivalent to its pointwise integral equation on the
nuclear support, since the densities vanish outside this interval. -/
theorem convolutionRepresentation_iff_perNucleon_eq_integral (φ : NucleonMomentumDistribution nuc)
    (fN : Pdf Flavor) : f.ConvolutionRepresentation φ fN ↔
    ∀ i x Q2, x ∈ Ioc (0 : ℝ) nuc.massNumber → f.perNucleon i x Q2 =
      ∫ y in x..nuc.massNumber, φ.density y * fN i (x / y) Q2 / y := by
  rw [convolutionRepresentation_iff]
  constructor
  · rintro rfl i x Q2 hx
    exact φ.convolve_perNucleon_eq_integral fN i Q2 hx
  · intro h
    ext i x Q2
    by_cases hx : x ∈ Ioc (0 : ℝ) nuc.massNumber
    · rw [h i x Q2 hx, φ.convolve_perNucleon_eq_integral fN i Q2 hx]
    · rw [f.perNucleon_eq_zero_of_notMem i x Q2 hx,
        (φ.convolve fN).perNucleon_eq_zero_of_notMem i x Q2 hx]

/-- Under the convolution representation, every convergent natural moment factorises. -/
theorem ConvolutionRepresentation.integral_pow_mul {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    ∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 =
      (∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y) * mellinMoment fN n i Q2 := by
  rw [(f.convolutionRepresentation_iff φ fN).1 h]
  exact φ.integral_pow_mul_convolve fN i Q2 n hf

/-- Number moments per nucleon are preserved by the convolution representation. -/
theorem ConvolutionRepresentation.integral_density {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (i : Flavor) (Q2 : ℝ) (hf : MellinDisConvergent (fun z => fN i z Q2) 1) :
    ∫ x in (0 : ℝ)..nuc.massNumber, f.perNucleon i x Q2 = mellinMoment fN 0 i Q2 := by
  simpa using h.integral_pow_mul i Q2 0 (by simpa using hf)

/-- Momentum moments per nucleon are preserved if nucleons carry all the nuclear momentum. -/
theorem ConvolutionRepresentation.integral_mul_density {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (hφ : φ.NucleonsCarryAllMomentum) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 2) :
    ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 = mellinMoment fN 1 i Q2 := by
  have h' := h.integral_pow_mul i Q2 1 (by convert hf using 1; norm_num)
  simpa [pow_one, φ.nucleonsCarryAllMomentum_iff.mp hφ] using h'

/-- The momentum sum rule of the convolution model is equivalent to the free-nucleon momentum
sum rule when nucleons carry all nuclear momentum. -/
theorem ConvolutionRepresentation.momentumSumRule_iff [Fintype Flavor] {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (hφ : φ.NucleonsCarryAllMomentum) (Q2 : ℝ)
    (hf : ∀ i, MellinDisConvergent (fun z => fN i z Q2) 2) :
    f.MomentumSumRule Q2 ↔ ∑ i, mellinMoment fN 1 i Q2 = 1 := by
  simp only [NuclearPdf.momentumSumRule_iff, h.integral_mul_density hφ _ Q2 (hf _)]

/-- The signed valence number sum rule is preserved by the convolution model. The quark and
antiquark densities need convergent momentum moments, and only their difference needs a convergent
number moment. This permits individually divergent quark and antiquark number integrals. -/
theorem ConvolutionRepresentation.numberSumRule_iff_integral_valenceDensity
    {f : NuclearPdf nuc (Species Flavor)} {φ : NucleonMomentumDistribution nuc}
    {fN : Pdf (Species Flavor)} (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 count : ℝ)
    (hq : MellinDisConvergent (fun z => fN (.quark i) z Q2) 2)
    (hqbar : MellinDisConvergent (fun z => fN (.antiquark i) z Q2) 2)
    (hv : MellinDisConvergent (valenceDensity fN i Q2) 1) :
    f.NumberSumRule i Q2 count ↔ (∫ z in (0 : ℝ)..1, valenceDensity fN i Q2 z) = count := by
  let vN : Pdf Flavor := fun j z q => valenceDensity fN j q z
  have hφ : MellinDisConvergent φ.unitDensity (2 : ℝ) := by
    convert φ.mellinDisConvergent_unitDensity 1 using 1; norm_num
  have hqbar' : MellinDisConvergent (-(fun z => fN (.antiquark i) z Q2)) (2 : ℝ) := by
    rw [funext fun z => Pi.neg_apply (fun z => fN (.antiquark i) z Q2) z]
    simpa only [neg_one_mul, Complex.ofReal_ofNat] using hqbar.const_mul (-1)
  -- Take the valence combination after convolution, using distributivity in the weighted
  -- integrable space to allow sea densities with non-integrable zeroth moments.
  have hadd := mellinConv_add_right_ae hφ (by simpa using hq) hqbar'
  have hEq : (fun u => (φ.convolve vN).perNucleus i u Q2) =ᵐ[volume.restrict (Ioc 0 1)]
      valenceDensity f.perNucleus i Q2 := by
    rw [(f.convolutionRepresentation_iff φ fN).1 h]
    filter_upwards [hadd] with u hu
    simp only [NucleonMomentumDistribution.convolve_perNucleus, valenceDensity_apply, ← mul_sub]
    congr 1
    simpa only [vN, valenceDensity_apply, Pi.neg_apply, ← sub_eq_add_neg,
      mellinConv_neg_right] using hu
  have hi := φ.intervalIntegrable_convolve_perNucleon vN i Q2 hv
  have hu : IntervalIntegrable (fun u => (φ.convolve vN).perNucleus i u Q2) volume 0 1 :=
    ((φ.convolve vN).intervalIntegrable_perNucleus_iff i Q2 0 1).2 (by simpa using hi)
  have hEq' : (fun u => (φ.convolve vN).perNucleus i u Q2) =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)]
      valenceDensity f.perNucleus i Q2 := by
    simpa only [uIoc_of_le zero_le_one] using hEq
  have hiv := hu.congr_ae hEq'
  have hm := (φ.convolve vN).mellinMoment_zero_perNucleus i Q2
  rw [(convolutionRepresentation_convolve φ vN).integral_density i Q2 hv] at hm
  have hmoment : mellinMoment f.valencePdf.perNucleus 0 i Q2 =
      nuc.massNumber * (∫ z in (0 : ℝ)..1, valenceDensity fN i Q2 z) := by
    simp only [mellinMoment_eq_intervalIntegral, pow_zero, one_mul, vN] at hm
    simp only [mellinMoment_eq_intervalIntegral, pow_zero, one_mul, valencePdf_perNucleus_apply]
    exact (intervalIntegral.integral_congr_ae_restrict hEq').symm.trans hm
  rw [f.numberSumRule_iff_mellinMoment_zero_valencePdf_perNucleus, and_iff_right hiv, hmoment,
    mul_right_inj' (nuc.cast_massNumber_pos (α := ℝ)).ne']

/-- For separately integrable quark and antiquark densities, the valence sum rule agrees with
`PDF.valenceNumber` of the free-nucleon reference. -/
theorem ConvolutionRepresentation.numberSumRule_iff {f : NuclearPdf nuc (Species Flavor)}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf (Species Flavor)}
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 count : ℝ)
    (hq : MellinDisConvergent (fun z => fN (.quark i) z Q2) 1)
    (hqbar : MellinDisConvergent (fun z => fN (.antiquark i) z Q2) 1) :
    f.NumberSumRule i Q2 count ↔ PDF.valenceNumber fN i Q2 = count := by
  have hiq : IntervalIntegrable (fun z => fN (.quark i) z Q2) volume 0 1 := by
    simpa only [mellinDisConvergent_iff_integrableOn_rpow_mul, Complex.one_re, sub_self,
      Real.rpow_zero, one_mul, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] using hq
  have hiqbar : IntervalIntegrable (fun z => fN (.antiquark i) z Q2) volume 0 1 := by
    simpa only [mellinDisConvergent_iff_integrableOn_rpow_mul, Complex.one_re, sub_self,
      Real.rpow_zero, one_mul, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      using hqbar
  have hv : MellinDisConvergent (valenceDensity fN i Q2) 1 := by
    rw [funext (valenceDensity_apply fN i Q2)]
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hq.add (hqbar.const_mul (-1))
  rw [h.numberSumRule_iff_integral_valenceDensity i Q2 count
    (hq.of_re_le_re (by norm_num)) (hqbar.of_re_le_re (by norm_num)) hv,
    PDF.valenceNumber_eq_intervalIntegral_valenceDensity hiq hiqbar]

end NuclearPdf
end EpsilonEridani.Particles.Parton.PDF
