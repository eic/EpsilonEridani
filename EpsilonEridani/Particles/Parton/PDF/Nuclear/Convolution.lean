/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.NumberSumRule
public import EpsilonEridani.QFT.Factorization.Convolution.Weighted
import EpsilonEridani.Mathematics.Analysis.Convex.SpecificFunctions.BasicExtensions

/-!
# Nucleon light-cone momentum distributions and nuclear convolution

In the nucleon convolution model a nucleon carries light-cone momentum fraction `y` relative to
`P_A / A`, and the parton it contains carries fraction `x / y` relative to that nucleon.
The nucleon momentum density `φ_A` is probability normalised on `(0, A]`. Its first moment equals
one only if nucleons carry all the nuclear momentum; its moments of order below zero or above one,
such as the second, then exceed one
(`NucleonsCarryAllMomentum.one_lt_integral_rpow_mul_density_of_neg_or_one_lt`,
`NucleonsCarryAllMomentum.one_lt_integral_sq_mul_density`), and the second moment bounds those of
order at most one from below
(`NucleonsCarryAllMomentum.rpow_integral_sq_mul_density_le_integral_rpow_mul_density`).
Convolving an isospin-appropriate free nucleon PDF with this density is a model of the nuclear PDF;
the convolution representation is an explicit hypothesis on the nuclear PDF.

The convolution and the factorisation of its moments use only the support and the unit integral
of the density, so they are stated for a `NucleonLightConeDistribution`, which may change sign.
This covers the spin-dependent light-cone distributions of a nucleon in a polarised nucleus; the
probability density `NucleonMomentumDistribution` is a non-negative such distribution.

The rescaled density `A φ_A(A u)` has unit integral in the unit-interval variable
`u = y / A`. This allows the use of `Convolution.mellinConv`, the unit-interval collinear
convolution, for nuclei of arbitrary mass number. The natural moments of the nuclear convolution
factorise into the moments of the nucleon momentum density and those of the free PDF, by
`mellinDis_mellinConv`. Weighted almost-everywhere subtraction (`mellinConv_sub_right_ae`) also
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

/-- For `x > 0` and `y ∈ (x, A]`, the value `f^N(x / y) / y` is bounded by `C / x` when
`|f^N| ≤ C` on `[x / A, 1)`, the range of `x / y`. This bounds the free-density factor of the
nucleon convolution integrand. -/
theorem Pdf.abs_apply_div_div_le {Flavor : Type} (fN : Pdf Flavor) (i : Flavor) {x y A : ℝ}
    (Q2 : ℝ) (hx : 0 < x) {C : ℝ} (hC : ∀ z ∈ Ico (x / A) 1, |fN i z Q2| ≤ C)
    (hy : y ∈ Ioc x A) : |fN i (x / y) Q2 / y| ≤ C / x := by
  have hy0 : 0 < y := hx.trans hy.1
  have hz : |fN i (x / y) Q2| ≤ C :=
    hC _ ⟨div_le_div_of_nonneg_left hx.le hy0 hy.2, (div_lt_one hy0).2 hy.1⟩
  rw [abs_div, abs_of_pos hy0]
  exact div_le_div₀ ((abs_nonneg _).trans hz) hz hx hy.1.le

/-- A distribution in the nucleon light-cone momentum fraction relative to `P_A / A`, with
support `(0, A]` and unit integral but no sign condition. The probability densities of the
unpolarised convolution model are the non-negative ones (`NucleonMomentumDistribution`); the
spin-dependent light-cone distributions of a nucleon in a polarised nucleus have unit integral
but may change sign. The convolution with a free-nucleon density and the factorisation of its
moments use only the support and the normalisation. -/
@[ext]
structure NucleonLightConeDistribution (nuc : Nucleus) where
  /-- The nucleon light-cone distribution. -/
  density : ℝ → ℝ
  /-- The distribution vanishes outside the nuclear support. -/
  density_eq_zero_of_notMem : ∀ y, y ∉ Ioc (0 : ℝ) nuc.massNumber → density y = 0
  /-- The distribution has unit integral. -/
  integral_density : ∫ y in (0 : ℝ)..nuc.massNumber, density y = 1

/-- The probability density of the nucleon light-cone momentum fraction relative to `P_A / A`,
a non-negative `NucleonLightConeDistribution`: support `(0, A]` and unit integral. The momentum
normalisation is a separate hypothesis. -/
@[ext]
structure NucleonMomentumDistribution (nuc : Nucleus) extends NucleonLightConeDistribution nuc where
  /-- The probability density is non-negative. -/
  density_nonneg : ∀ y, 0 ≤ density y

namespace NucleonLightConeDistribution

variable {nuc : Nucleus} (φ : NucleonLightConeDistribution nuc)

attribute [simp] integral_density

/-- The distribution is integrable on the nuclear interval. -/
theorem intervalIntegrable_density : IntervalIntegrable φ.density volume 0 nuc.massNumber :=
  intervalIntegral.intervalIntegrable_of_integral_ne_zero (by simp)

/-- The distribution is integrable on the whole real line, as it is integrable on the nuclear
interval and vanishes outside it. -/
theorem integrable_density : Integrable φ.density :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le nuc.cast_massNumber_pos.le).1
    φ.intervalIntegrable_density).integrable_of_forall_notMem_eq_zero φ.density_eq_zero_of_notMem

/-- The moments of natural order of a nucleon light-cone distribution converge. -/
theorem intervalIntegrable_pow_mul_density (n : ℕ) :
    IntervalIntegrable (fun y => y ^ n * φ.density y) volume 0 nuc.massNumber :=
  φ.intervalIntegrable_density.continuousOn_mul (continuous_pow n).continuousOn

/-- The first moment of a nucleon light-cone distribution converges. -/
theorem intervalIntegrable_mul_density :
    IntervalIntegrable (fun y => y * φ.density y) volume 0 nuc.massNumber := by
  simpa only [pow_one] using φ.intervalIntegrable_pow_mul_density 1

/-- The moments of non-negative real order of a nucleon light-cone distribution converge. -/
theorem intervalIntegrable_rpow_mul_density {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber :=
  φ.intervalIntegrable_density.continuousOn_mul (Real.continuous_rpow_const ha).continuousOn

/-- The distribution has unit integral over the whole real line, as it has unit integral over
the nuclear interval and vanishes outside it. -/
@[simp]
theorem integral_density_eq_one : ∫ y, φ.density y = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero φ.density_eq_zero_of_notMem,
    ← intervalIntegral.integral_of_le nuc.cast_massNumber_pos.le, φ.integral_density]

/-- The light-cone distribution in the variable `u = y / A`. -/
def unitDensity (u : ℝ) : ℝ := nuc.massNumber * φ.density (nuc.massNumber * u)

@[simp]
lemma unitDensity_apply (u : ℝ) :
    φ.unitDensity u = nuc.massNumber * φ.density (nuc.massNumber * u) := (rfl)

/-- The rescaled distribution vanishes outside `(0, 1]`. -/
lemma unitDensity_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Ioc (0 : ℝ) 1) : φ.unitDensity u = 0 := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  rw [unitDensity_apply, φ.density_eq_zero_of_notMem _ (by
    simpa only [mem_Ioc, mul_pos_iff_of_pos_left hA, mul_le_iff_le_one_right hA] using hu),
    mul_zero]

/-- Transport a weighted interval integral from the variable `u` to `y = A u`. -/
theorem integral_comp_mul_mul_unitDensity (w : ℝ → ℝ) (a b : ℝ) :
    ∫ u in a..b, w (nuc.massNumber * u) * φ.unitDensity u =
      ∫ y in nuc.massNumber * a..nuc.massNumber * b, w y * φ.density y := by
  simp only [unitDensity_apply, mul_left_comm (w _) (nuc.massNumber : ℝ),
    intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul] using
    intervalIntegral.smul_integral_comp_mul_left (fun y => w y * φ.density y)
      (a := a) (b := b) (nuc.massNumber : ℝ)

-- Apply the normalization before `unitDensity_apply` unfolds the integrand.
/-- The rescaled distribution has unit integral. -/
@[simp↓]
theorem integral_unitDensity : ∫ u in (0 : ℝ)..1, φ.unitDensity u = 1 := by
  calc
    _ = ∫ y in (0 : ℝ)..nuc.massNumber, φ.density y := by
      simpa only [one_mul, mul_zero, mul_one] using
        φ.integral_comp_mul_mul_unitDensity (fun _ => 1) 0 1
    _ = 1 := φ.integral_density

/-- The rescaled distribution has an absolutely convergent Mellin transform
at every index with real part at least one. -/
theorem mellinDisConvergent_unitDensity {N : ℂ} (hN : 1 ≤ N.re) :
    MellinDisConvergent φ.unitDensity N := by
  have hi : IntervalIntegrable φ.unitDensity volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by simp)
  exact (mellinDisConvergent_one_iff_intervalIntegrable.mpr hi).of_re_le_re
    (by simpa only [Complex.one_re] using hN)

/-- Moments of real order in the two momentum variables differ by the corresponding power of `A`. -/
theorem rpow_mul_integral_rpow_mul_unitDensity (a : ℝ) :
    (nuc.massNumber : ℝ) ^ a * (∫ u in (0 : ℝ)..1, u ^ a * φ.unitDensity u) =
      ∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y := by
  have h := φ.integral_comp_mul_mul_unitDensity (· ^ a) 0 1
  rw [mul_zero, mul_one] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  simp only [Real.mul_rpow nuc.cast_massNumber_pos.le hu.1, mul_assoc]

/-- Natural moments in the two momentum variables differ by the corresponding power of `A`. -/
theorem pow_mul_integral_pow_mul_unitDensity (n : ℕ) :
    (nuc.massNumber : ℝ) ^ n * (∫ u in (0 : ℝ)..1, u ^ n * φ.unitDensity u) =
      ∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y := by
  simpa only [Real.rpow_natCast] using φ.rpow_mul_integral_rpow_mul_unitDensity n

/-- The moment of real order `a` converges in the variable `u = y / A` if and only if it converges
in the variable `y`. -/
theorem intervalIntegrable_rpow_mul_unitDensity_iff {a : ℝ} :
    IntervalIntegrable (fun u => u ^ a * φ.unitDensity u) volume 0 1 ↔
      IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have hAa := (Real.rpow_pos_of_pos hA a).ne'
  have hcomp := IntervalIntegrable.comp_mul_left_iff (f := fun y => y ^ a * φ.density y)
    (a := 0) (b := nuc.massNumber) hA.ne'
  rw [zero_div, div_self hA.ne'] at hcomp
  rw [← hcomp]
  refine ⟨fun h => (h.const_mul ((nuc.massNumber : ℝ) ^ a / nuc.massNumber)).congr fun u hu => ?_,
    fun h => (h.const_mul (nuc.massNumber / (nuc.massNumber : ℝ) ^ a)).congr fun u hu => ?_⟩ <;>
  · rw [uIoc_of_le zero_le_one] at hu
    simp only [unitDensity_apply, Real.mul_rpow hA.le hu.1.le]
    field_simp

variable {Flavor : Type}

/-- The nuclear PDF predicted by convolution with the free-nucleon PDF `fN`. In the per-nucleus
variable `x_A = x / A`, the convolution is multiplied by `A` to count nucleons. -/
def convolve (fN : Pdf Flavor) : NuclearPdf nuc Flavor :=
  NuclearPdf.ofPerNucleus nuc (fun i xA Q2 => nuc.massNumber *
    mellinConv φ.unitDensity (fun z => fN i z Q2) xA) (fun i xA Q2 hx => by
      rw [mellinConv_apply_eq_zero_of_notMem _ _ hx, mul_zero])

/-- Convolution in the per-nucleus convention, using the rescaled momentum density. -/
@[simp high]
lemma convolve_perNucleus (fN : Pdf Flavor) (i : Flavor) (xA Q2 : ℝ) :
    (φ.convolve fN).perNucleus i xA Q2 =
      nuc.massNumber * mellinConv φ.unitDensity (fun z => fN i z Q2) xA := by
  rw [convolve, NuclearPdf.perNucleus_ofPerNucleus]

/-- Convolution in the per-nucleon convention, using the rescaled momentum density. -/
@[simp]
lemma convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) :
    (φ.convolve fN).perNucleon i x Q2 =
      mellinConv φ.unitDensity (fun z => fN i z Q2) (x / nuc.massNumber) / nuc.massNumber := by
  rw [NuclearPdf.perNucleon_eq_perNucleus_div, convolve_perNucleus]
  have hA : (nuc.massNumber : ℝ) ≠ 0 := nuc.cast_massNumber_pos.ne'
  field_simp

/-- An absolutely integrable free density yields an integrable per-nucleus convolution. -/
theorem intervalIntegrable_convolve_perNucleus (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 1) :
    IntervalIntegrable (fun xA => (φ.convolve fN).perNucleus i xA Q2) volume 0 1 := by
  have hφ : MellinDisConvergent φ.unitDensity 1 :=
    φ.mellinDisConvergent_unitDensity (by simp)
  have hi := mellinDisConvergent_one_iff_intervalIntegrable.mp (hφ.mellinConv hf)
  simpa only [convolve_perNucleus] using hi.const_mul (nuc.massNumber : ℝ)

/-- If the `n`-th Mellin moment of the free density converges, the integrand of the `n`-th moment
of the per-nucleon convolution is integrable on the nuclear interval. -/
theorem intervalIntegrable_pow_mul_convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ)
    (n : ℕ) (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    IntervalIntegrable (fun x => x ^ n * (φ.convolve fN).perNucleon i x Q2)
      volume 0 nuc.massNumber := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := nuc.cast_massNumber_pos.ne'
  have hi := mellinDisConvergent_natCast_add_one_iff_intervalIntegrable.1
    ((φ.mellinDisConvergent_unitDensity (by simp)).mellinConv hf)
  -- Substitute `x = A u`, which turns the per-nucleon convolution into the unit-interval one.
  have hcomp := IntervalIntegrable.comp_mul_left_iff
    (f := fun x => x ^ n * (φ.convolve fN).perNucleon i x Q2) (a := 0) (b := nuc.massNumber) hA
  simp only [zero_div, div_self hA] at hcomp
  refine hcomp.1 ?_
  have hEq : (fun u : ℝ => (nuc.massNumber * u) ^ n *
      (φ.convolve fN).perNucleon i (nuc.massNumber * u) Q2) = fun u =>
        (nuc.massNumber : ℝ) ^ n / nuc.massNumber *
          (u ^ n * mellinConv φ.unitDensity (fun z => fN i z Q2) u) := by
    funext u
    rw [convolve_perNucleon, mul_div_cancel_left₀ _ hA, mul_pow]
    ring
  rw [hEq]
  exact hi.const_mul _

/-- An absolutely integrable free density yields an integrable per-nucleon convolution. -/
theorem intervalIntegrable_convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 1) :
    IntervalIntegrable (fun x => (φ.convolve fN).perNucleon i x Q2) volume 0 nuc.massNumber := by
  simpa using φ.intervalIntegrable_pow_mul_convolve_perNucleon fN i Q2 0 (by simpa using hf)

/-- The nucleon convolution on the full nuclear support, `∫_x^A φ_A(y) f_N(x/y) dy/y`. -/
theorem convolve_perNucleon_eq_integral (fN : Pdf Flavor) (i : Flavor) {x : ℝ} (Q2 : ℝ)
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) :
    (φ.convolve fN).perNucleon i x Q2 =
      ∫ y in x..nuc.massNumber, φ.density y * fN i (x / y) Q2 / y := by
  have hA : (0 : ℝ) < nuc.massNumber := nuc.cast_massNumber_pos
  have hxA : x / nuc.massNumber ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hx.1 hA, (div_le_one hA).2 hx.2⟩
  rw [convolve_perNucleon, mellinConv_apply_of_mem _ _ hxA, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hxA.2, ← intervalIntegral.integral_div]
  calc
    _ = ∫ u in x / nuc.massNumber..1,
          (fN i (x / (nuc.massNumber * u)) Q2 / (nuc.massNumber * u)) * φ.unitDensity u := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [div_div, div_mul_eq_mul_div, mul_comm u (nuc.massNumber : ℝ),
        mul_comm (φ.unitDensity u)]
    _ = _ := by
      simpa only [mul_div_cancel₀ _ hA.ne', mul_one, div_mul_eq_mul_div, mul_comm] using
        φ.integral_comp_mul_mul_unitDensity (fun y => fN i (x / y) Q2 / y) (x / nuc.massNumber) 1

/-- The integrand `φ_A(y) f^N(x / y) / y` of the nucleon convolution at `x ∈ (0, A]` is integrable
on `[x, A]` when the free density `f^N` is continuous on `(0, 1)` and bounded on `[x / A, 1)`, the
range of its argument `x / y`. -/
theorem intervalIntegrable_convolve_integrand (fN : Pdf Flavor) (i : Flavor) {x : ℝ} (Q2 : ℝ)
    (hx : x ∈ Ioc (0 : ℝ) nuc.massNumber) (hc : ContinuousOn (fN i · Q2) (Ioo 0 1)) {C : ℝ}
    (hC : ∀ z ∈ Ico (x / nuc.massNumber) 1, |fN i z Q2| ≤ C) :
    IntervalIntegrable (fun y => φ.density y * fN i (x / y) Q2 / y) volume x nuc.massNumber := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
  simp only [mul_div_assoc]
  refine φ.integrable_density.integrableOn.mul_bdd (c := C / x) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.div (hc.comp (continuousOn_const.div continuousOn_id
      fun y hy => (hx.1.trans hy.1).ne') fun y hy => ?_) continuousOn_id
      fun y hy => (hx.1.trans hy.1).ne'
    exact ⟨div_pos hx.1 (hx.1.trans hy.1), (div_lt_one (hx.1.trans hy.1)).2 hy.1⟩
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun y hy =>
      (Real.norm_eq_abs _).trans_le (fN.abs_apply_div_div_le i Q2 hx.1 hC hy)

/-- Every convergent natural moment of the convolution factorises into the moment of the
light-cone distribution and the Mellin moment of the free density. -/
theorem integral_pow_mul_convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    ∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * (φ.convolve fN).perNucleon i x Q2 =
      (∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y) * mellinMoment fN n i Q2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := nuc.cast_massNumber_pos.ne'
  have hm := moment_mellinConv φ.unitDensity (fun z => fN i z Q2) n
    (φ.mellinDisConvergent_unitDensity (by simp)) hf
  simp only [← intervalIntegral.integral_of_le zero_le_one,
    ← mellinMoment_eq_intervalIntegral fN n i Q2] at hm
  have hn := (φ.convolve fN).pow_mul_mellinMoment_perNucleus n i Q2
  rw [mellinMoment_eq_intervalIntegral] at hn
  simp only [convolve_perNucleus,
    mul_left_comm (_ ^ n) (nuc.massNumber : ℝ), intervalIntegral.integral_const_mul] at hn
  rw [hm, ← mul_assoc ((nuc.massNumber : ℝ) ^ n), φ.pow_mul_integral_pow_mul_unitDensity] at hn
  exact mul_left_cancel₀ hA hn.symm

/-- The number moment per nucleon of the convolution is the number moment of the free density:
only the unit integral of the light-cone distribution enters. -/
theorem integral_convolve_perNucleon (fN : Pdf Flavor) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 1) :
    ∫ x in (0 : ℝ)..nuc.massNumber, (φ.convolve fN).perNucleon i x Q2 = mellinMoment fN 0 i Q2 := by
  simpa using φ.integral_pow_mul_convolve_perNucleon fN i Q2 0 (by simpa using hf)

end NucleonLightConeDistribution

namespace NucleonMomentumDistribution

variable {nuc : Nucleus} (φ : NucleonMomentumDistribution nuc)

/-- The hypothesis that all nuclear light-cone momentum is carried by nucleons. -/
def NucleonsCarryAllMomentum : Prop :=
  ∫ y in (0 : ℝ)..nuc.massNumber, y * φ.density y = 1

lemma nucleonsCarryAllMomentum_iff : φ.NucleonsCarryAllMomentum ↔
    ∫ y in (0 : ℝ)..nuc.massNumber, y * φ.density y = 1 := Iff.rfl

variable {φ} in
/-- **Moments of order below zero or above one exceed one.** If the nucleons carry all the nuclear
momentum, the moment of order `a < 0` or `1 < a` of their light-cone momentum fraction is larger
than one. The inequality is strict because a nucleon momentum distribution has a density, so `y` is
not concentrated at `y = 1`. -/
theorem NucleonsCarryAllMomentum.one_lt_integral_rpow_mul_density_of_neg_or_one_lt
    (hφ : φ.NucleonsCarryAllMomentum) {a : ℝ} (ha : a < 0 ∨ 1 < a)
    (hint : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber) :
    1 < ∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y := by
  have hA : (0 : ℝ) ≤ nuc.massNumber := nuc.cast_massNumber_pos.le
  have h0 := φ.intervalIntegrable_density.const_mul (1 - a)
  have h1 := φ.intervalIntegrable_mul_density.const_mul a
  have hB : ∀ y : ℝ, 0 < y → y ≠ 1 → 1 - a + a * y < y ^ a := fun y hy hy1 => by
    have h : 1 + a * (y - 1) < (1 + (y - 1)) ^ a := ha.elim
      (one_add_mul_self_lt_rpow_one_add_of_neg (by linarith) (sub_ne_zero.2 hy1))
      (one_add_mul_self_lt_rpow_one_add (by linarith) (sub_ne_zero.2 hy1))
    rw [add_sub_cancel] at h
    linarith
  have hne : ∀ᵐ y ∂volume.restrict (Ioc (0 : ℝ) nuc.massNumber), y ≠ 1 :=
    ae_restrict_of_ae (Measure.ae_ne volume 1)
  -- The integral of `(1 - a + a y) φ_A` is one, and it lies strictly below that of `y ^ a φ_A`.
  have hone : ∫ y in (0 : ℝ)..nuc.massNumber, ((1 - a) * φ.density y + a * (y * φ.density y)) =
      1 := by
    rw [intervalIntegral.integral_add h0 h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, φ.integral_density,
      φ.nucleonsCarryAllMomentum_iff.1 hφ]
    ring
  rw [← hone]
  refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hA
    (h0.add h1) hint ?_ fun hnull => ?_
  · filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with y hy1 hy
    linarith [mul_le_mul_of_nonneg_right (hB y hy.1 hy1).le (φ.density_nonneg y)]
  -- Equality almost everywhere would force `φ_A = 0`, against its unit integral.
  · have hφ0 : φ.density =ᵐ[volume.restrict (Ioc (0 : ℝ) nuc.massNumber)] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull, hne,
        ae_restrict_mem measurableSet_Ioc] with y hy' hy1 hy
      by_contra hφy
      refine hy' ?_
      linarith [mul_lt_mul_of_pos_right (hB y hy.1 hy1) ((φ.density_nonneg y).lt_of_ne' hφy)]
    have h := φ.integral_density
    rw [intervalIntegral.integral_of_le hA, integral_congr_ae hφ0] at h
    simp at h

variable {φ} in
/-- If the nucleons carry all the nuclear momentum, the second moment of their light-cone momentum
fraction is larger than one, the square of the mean: the fraction has positive variance. -/
theorem NucleonsCarryAllMomentum.one_lt_integral_sq_mul_density (hφ : φ.NucleonsCarryAllMomentum) :
    1 < ∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y := by
  simpa only [Real.rpow_two] using
    hφ.one_lt_integral_rpow_mul_density_of_neg_or_one_lt (Or.inr one_lt_two)
      (φ.intervalIntegrable_rpow_mul_density zero_le_two)

variable {φ} in
/-- **The lower bound on the fractional moments.** If the nucleons carry all the nuclear momentum,
the moment of order `a ≤ 1` of their light-cone momentum fraction is at least `⟨y²⟩ ^ (a - 1)`, with
`⟨y²⟩` the second moment. This is Jensen's inequality for the convex function `y ↦ y ^ (a - 1)` and
the probability density `y φ_A(y)`. -/
theorem NucleonsCarryAllMomentum.rpow_integral_sq_mul_density_le_integral_rpow_mul_density
    (hφ : φ.NucleonsCarryAllMomentum) {a : ℝ} (ha : a ≤ 1)
    (hint : IntervalIntegrable (fun y => y ^ a * φ.density y) volume 0 nuc.massNumber) :
    (∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y) ^ (a - 1) ≤
      ∫ y in (0 : ℝ)..nuc.massNumber, y ^ a * φ.density y := by
  set m := ∫ y in (0 : ℝ)..nuc.massNumber, y ^ 2 * φ.density y with hm_def
  have hm : 0 < m := one_pos.trans hφ.one_lt_integral_sq_mul_density
  have h1 := φ.intervalIntegrable_mul_density
  have h2 := φ.intervalIntegrable_pow_mul_density 2
  -- The tangent line of `y ^ (a - 1)` at `y = m`, multiplied by `y`.
  have hpt : ∀ y : ℝ, 0 < y →
      m ^ (a - 1) * ((2 - a) * y + (a - 1) / m * y ^ 2) ≤ y ^ a := fun y hy => by
    have hB := one_add_mul_self_le_rpow_one_add_of_nonpos (s := y / m - 1)
      (by linarith [div_pos hy hm]) (sub_nonpos.2 ha)
    rw [add_sub_cancel, Real.div_rpow hy.le hm.le, le_div_iff₀ (Real.rpow_pos_of_pos hm _)] at hB
    calc m ^ (a - 1) * ((2 - a) * y + (a - 1) / m * y ^ 2)
        = (1 + (a - 1) * (y / m - 1)) * m ^ (a - 1) * y := by ring
      _ ≤ y ^ (a - 1) * y := mul_le_mul_of_nonneg_right hB hy.le
      _ = y ^ a := by rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo nuc.cast_massNumber_pos.le
    (((h1.const_mul (2 - a)).add (h2.const_mul ((a - 1) / m))).const_mul (m ^ (a - 1))) hint
    fun y hy => by
      have := mul_le_mul_of_nonneg_right (hpt y hy.1) (φ.density_nonneg y)
      linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (h1.const_mul _)
    (h2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    φ.nucleonsCarryAllMomentum_iff.1 hφ, ← hm_def, div_mul_cancel₀ _ hm.ne'] at hle
  linarith

/-- The rescaling preserves non-negativity of the probability density. -/
lemma unitDensity_nonneg (u : ℝ) : 0 ≤ φ.unitDensity u := by
  rw [NucleonLightConeDistribution.unitDensity_apply]
  positivity [φ.density_nonneg (nuc.massNumber * u)]

variable {Flavor : Type}

/-- A non-negative free-nucleon PDF yields a non-negative nuclear PDF in the convolution model. -/
theorem convolve_perNucleon_nonneg (fN : Pdf Flavor) (i : Flavor) (x Q2 : ℝ)
    (hf : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i z Q2) :
    0 ≤ (φ.convolve fN).perNucleon i x Q2 := by
  rw [NucleonLightConeDistribution.convolve_perNucleon]
  exact div_nonneg (mellinConv_apply_nonneg (fun z _ => φ.unitDensity_nonneg z) hf _)
    nuc.cast_massNumber_pos.le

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

/-- Under the convolution representation, a free-nucleon density non-negative on `(0, 1]` gives a
non-negative nuclear density. -/
theorem ConvolutionRepresentation.perNucleon_nonneg {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (i : Flavor) (x Q2 : ℝ) (hfN : ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ fN i z Q2) :
    0 ≤ f.perNucleon i x Q2 := by
  obtain rfl := (f.convolutionRepresentation_iff φ fN).1 h
  exact φ.convolve_perNucleon_nonneg fN i x Q2 hfN

/-- Under the convolution representation, the integrand of every convergent natural moment is
integrable on the nuclear interval. -/
theorem ConvolutionRepresentation.intervalIntegrable_pow_mul_perNucleon {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    IntervalIntegrable (fun x => x ^ n * f.perNucleon i x Q2) volume 0 nuc.massNumber := by
  obtain rfl := (f.convolutionRepresentation_iff φ fN).1 h
  exact φ.intervalIntegrable_pow_mul_convolve_perNucleon fN i Q2 n hf

/-- Under the convolution representation, every convergent natural moment factorises. -/
theorem ConvolutionRepresentation.integral_pow_mul_perNucleon {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (i : Flavor) (Q2 : ℝ) (n : ℕ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) ((n : ℂ) + 1)) :
    ∫ x in (0 : ℝ)..nuc.massNumber, x ^ n * f.perNucleon i x Q2 =
      (∫ y in (0 : ℝ)..nuc.massNumber, y ^ n * φ.density y) * mellinMoment fN n i Q2 := by
  obtain rfl := (f.convolutionRepresentation_iff φ fN).1 h
  exact φ.integral_pow_mul_convolve_perNucleon fN i Q2 n hf

/-- Number moments per nucleon are preserved by the convolution representation. -/
theorem ConvolutionRepresentation.integral_perNucleon {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (i : Flavor) (Q2 : ℝ) (hf : MellinDisConvergent (fun z => fN i z Q2) 1) :
    ∫ x in (0 : ℝ)..nuc.massNumber, f.perNucleon i x Q2 = mellinMoment fN 0 i Q2 := by
  obtain rfl := (f.convolutionRepresentation_iff φ fN).1 h
  exact φ.integral_convolve_perNucleon fN i Q2 hf

/-- Momentum moments per nucleon are preserved if nucleons carry all the nuclear momentum. -/
theorem ConvolutionRepresentation.integral_mul_perNucleon {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (hφ : φ.NucleonsCarryAllMomentum) (i : Flavor) (Q2 : ℝ)
    (hf : MellinDisConvergent (fun z => fN i z Q2) 2) :
    ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 = mellinMoment fN 1 i Q2 := by
  have h' := h.integral_pow_mul_perNucleon i Q2 1 (by convert hf using 1; norm_num)
  simpa [pow_one, φ.nucleonsCarryAllMomentum_iff.mp hφ] using h'

/-- The momentum sum rule of the convolution model is equivalent to the free-nucleon momentum
sum rule when nucleons carry all nuclear momentum. -/
theorem ConvolutionRepresentation.momentumSumRule_iff_sum_mellinMoment [Fintype Flavor]
    {f : NuclearPdf nuc Flavor}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf Flavor} (h : f.ConvolutionRepresentation φ fN)
    (hφ : φ.NucleonsCarryAllMomentum) (Q2 : ℝ)
    (hf : ∀ i, MellinDisConvergent (fun z => fN i z Q2) 2) :
    f.MomentumSumRule Q2 ↔ ∑ i, mellinMoment fN 1 i Q2 = 1 := by
  simp only [NuclearPdf.momentumSumRule_iff, h.integral_mul_perNucleon hφ _ Q2 (hf _)]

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
  let vN := quarkSubAntiquark fN
  have hvN : MellinDisConvergent (fun z => vN i z Q2) 1 := by
    simpa only [vN, quarkSubAntiquark_apply_eq_valenceDensity] using hv
  have hφ : MellinDisConvergent φ.unitDensity (2 : ℝ) :=
    φ.mellinDisConvergent_unitDensity (by norm_num)
  -- Take the valence combination after convolution, using distributivity in the weighted
  -- integrable space to allow sea densities with non-integrable zeroth moments.
  have hsub := mellinConv_sub_right_ae hφ (by simpa using hq) (by simpa using hqbar)
  have hEq : (fun u => (φ.convolve vN).perNucleus i u Q2) =ᵐ[volume.restrict (Ioc 0 1)]
      valenceDensity f.perNucleus i Q2 := by
    rw [(f.convolutionRepresentation_iff φ fN).1 h]
    filter_upwards [hsub] with u hu
    simp only [NucleonLightConeDistribution.convolve_perNucleus, valenceDensity_apply, ← mul_sub]
    congr 1
    simpa only [vN, quarkSubAntiquark_apply] using hu
  have hu := φ.intervalIntegrable_convolve_perNucleus vN i Q2 hvN
  have hEq' : (fun u => (φ.convolve vN).perNucleus i u Q2) =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)]
      valenceDensity f.perNucleus i Q2 := by
    simpa only [uIoc_of_le zero_le_one] using hEq
  have hiv := hu.congr_ae hEq'
  have hm := (φ.convolve vN).mellinMoment_zero_perNucleus i Q2
  rw [(convolutionRepresentation_convolve φ vN).integral_perNucleon i Q2 hvN] at hm
  have hmoment : mellinMoment f.valencePdf.perNucleus 0 i Q2 =
      nuc.massNumber * (∫ z in (0 : ℝ)..1, valenceDensity fN i Q2 z) := by
    simp only [mellinMoment_eq_intervalIntegral, pow_zero, one_mul, vN,
      quarkSubAntiquark_apply_eq_valenceDensity] at hm
    simp only [mellinMoment_eq_intervalIntegral, pow_zero, one_mul, valencePdf_perNucleus_apply]
    exact (intervalIntegral.integral_congr_ae_restrict hEq').symm.trans hm
  rw [f.numberSumRule_iff_mellinMoment_zero_valencePdf_perNucleus, and_iff_right hiv, hmoment,
    mul_right_inj' (nuc.cast_massNumber_pos (α := ℝ)).ne']

/-- For separately integrable quark and antiquark densities, the valence sum rule agrees with
`PDF.valenceNumber` of the free-nucleon reference. -/
theorem ConvolutionRepresentation.numberSumRule_iff_valenceNumber
    {f : NuclearPdf nuc (Species Flavor)}
    {φ : NucleonMomentumDistribution nuc} {fN : Pdf (Species Flavor)}
    (h : f.ConvolutionRepresentation φ fN) (i : Flavor) (Q2 count : ℝ)
    (hq : MellinDisConvergent (fun z => fN (.quark i) z Q2) 1)
    (hqbar : MellinDisConvergent (fun z => fN (.antiquark i) z Q2) 1) :
    f.NumberSumRule i Q2 count ↔ PDF.valenceNumber fN i Q2 = count := by
  have hiq := mellinDisConvergent_one_iff_intervalIntegrable.mp hq
  have hiqbar := mellinDisConvergent_one_iff_intervalIntegrable.mp hqbar
  have hv : MellinDisConvergent (valenceDensity fN i Q2) 1 := by
    simpa only [← valenceDensity_apply] using hq.sub hqbar
  rw [h.numberSumRule_iff_integral_valenceDensity i Q2 count
    (hq.of_re_le_re (by norm_num)) (hqbar.of_re_le_re (by norm_num)) hv,
    PDF.valenceNumber_eq_intervalIntegral_valenceDensity hiq hiqbar]

end NuclearPdf
end EpsilonEridani.Particles.Parton.PDF
