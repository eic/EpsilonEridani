/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Isospin
public import EpsilonEridani.QFT.Scattering.DIS.Isospin
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero

/-!
# The nuclear modification ratio and the structure-function ratio

A nuclear effect is quoted as a ratio to a free nucleon, and there are several such ratios. This
file defines them and proves the relations among them.

* The **modification ratio** `R_i^A(x, Q²) = f_i^A(x, Q²) / f_i^N(x, Q²)`
  (`NuclearPdf.modificationRatio`) is the per-nucleon nuclear density of flavour `i` over the
  density of a free-nucleon reference `f^N`, at the same momentum fraction and scale. The reference
  is an argument, not a default: the free proton `p`, the free neutron `n` and the isoscalar
  average `(p + n) / 2` (`isoscalarAverage`, in `Nuclear.Isospin`) give three different
  functions. The inverse ratio is affine in the reference (`inv_modificationRatio_lineMap`), so the
  isoscalar one is the harmonic mean of the other two (`inv_modificationRatio_isoscalarAverage`).
  For a weight `w`, the weighted deviation `w f_i^N (R_i^A - 1)` integrates to
  `∫ w f_i^A - ∫ w f_i^N` if the weighted nuclear density vanishes almost everywhere on the zero
  set of the reference (`NuclearPdf.integral_mul_modificationRatio_sub_one`), and to at most that
  where the weighted nuclear density is non-negative almost everywhere
  (`NuclearPdf.integral_mul_modificationRatio_sub_one_le`). The equality case is characterized by
  almost-everywhere vanishing of the weighted nuclear density on the reference zero set
  (`NuclearPdf.integral_mul_modificationRatio_sub_one_eq_iff`). The
  weight `x` gives the momentum sum-rule comparisons of `Nuclear.MomentumSumRule`, the weight `1`
  the valence-number comparisons of `Nuclear.ValenceCrossing`.
* The **structure-function ratio** `R_{F₂}^A(x, Q²) = F₂^A(x / A, Q²) / (A F₂^N(x, Q²))`
  (`structureFunctionRatio`) is what an experiment reports. Here `F₂^A` is the structure function
  of the whole nucleus, a function of the momentum fraction `x_A = x / A` relative to the nuclear
  momentum, and `x` is the per-nucleon momentum fraction of `NuclearPdf`.
* The **isoscalar-corrected ratio** (`isoscalarCorrectedRatio`) is the structure-function ratio with
  the free-nucleon denominator replaced by the isospin content of the nucleus itself, the nucleon
  average `(Z F₂^p + N F₂^n) / A` (`nucleonAverage`).

They are different functions, and the theorems below relate them.

* At leading order, `F₂ = x ∑_i e_i² f_i` (`QFT.Scattering.DIS.f2LO`), the per-nucleus structure
  function is `A` times the per-nucleon one (`NuclearPdf.f2LO_perNucleus_div`), so the
  structure-function ratio is the ratio of the per-nucleon structure functions
  (`NuclearPdf.structureFunctionRatio_f2LO`). Where the reference densities do not vanish on the
  charged flavours, it is the `Finset.centerMass` of the modification ratios with weights
  `e_i² f_i^N` (`NuclearPdf.structureFunctionRatio_f2LO_eq_centerMass`); hence, when moreover
  the total weight `∑ e_i² f_i^N` is nonzero, it equals a common value of the charged-flavour
  modification ratios (`NuclearPdf.structureFunctionRatio_f2LO_of_forall_modificationRatio_eq`),
  and, for positive reference densities on the charged flavours, at least one of which exists,
  it lies in every convex set containing them
  (`NuclearPdf.structureFunctionRatio_f2LO_mem`), and so lies below (above) `r` when they all do
  (`NuclearPdf.structureFunctionRatio_f2LO_le`, `NuclearPdf.structureFunctionRatio_f2LO_lt`,
  `NuclearPdf.le_structureFunctionRatio_f2LO`, `NuclearPdf.lt_structureFunctionRatio_f2LO`). None
  of this needs an isospin assumption.
* The isoscalar-corrected ratio and the ratio against the isoscalar average `(F₂^p + F₂^n) / 2` of
  the free-nucleon structure functions coincide exactly when the nucleus is isoscalar or the free
  proton and neutron structure functions agree at that point
  (`isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_iff`, which assumes only
  `F₂^A ≠ 0`); for lead-208 they differ wherever `F₂^A ≠ 0` and `F₂^p ≠ F₂^n`
  (`isoscalarCorrectedRatio_lead208_ne`). The "if" direction holds without `F₂^A ≠ 0`
  (`isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_of_isIsoscalar_or_eq`), and
  both rest on `nucleonAverage_eq_isoscalarAverage_iff`. The difference has a closed form. The
  nucleon average departs from the isoscalar average by `((Z - N) / (2 A)) (F₂^p - F₂^n)`
  (`nucleonAverage_sub_isoscalarAverage`), so the inverse ratios differ by
  `(Z - N) (F₂^p - F₂^n) / (2 F₂^A)` with no hypothesis
  (`inv_isoscalarCorrectedRatio_sub_inv_structureFunctionRatio_isoscalarAverage`). Where
  `Z F₂^p + N F₂^n` and `F₂^p + F₂^n` do not vanish, the corrected ratio `R_c` and the uncorrected
  ratio `R` satisfy `R_c - R = ((N - Z) / A) ((F₂^p - F₂^n) / (F₂^p + F₂^n)) R_c`
  (`isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage`). In the prefactor of
  `R_c` the nucleus enters only through its relative neutron excess `(N - Z) / A`, and the free
  nucleons only through the asymmetry of their structure functions. No assumption on the bound
  nucleons is needed. For lead-208 the excess is `11 / 52`
  (`isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208`). This is minus
  the factor `(Z - N) / A = -11 / 52` that dilutes the isovector combination of lead-208 under bound
  isospin symmetry (`NuclearPdf.IsospinDecomposition.perNucleon_sub_perNucleon_lead208`). At
  leading order, with light-quark charges and the free neutron the isospin conjugate of the free
  proton, `F₂^p - F₂^n = (x / 3) (q_u - q_d)`. Hence
  `R_c - R = (11 / 156) (x (q_u - q_d) / (F₂^p + F₂^n)) R_c` for lead-208
  (`isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208_f2LO`). Under bound
  isospin symmetry for `swap u d` the leading-order per-nucleon structure function of the nucleus
  is the isoscalar average of the bound-nucleon structure functions plus `(Z - N) / (2 A)` times
  their isovector difference
  (`NuclearPdf.IsospinDecomposition.f2LO_perNucleon_of_boundIsospinSymmetry`).
  For lead-208 this writes `R_c`, and with it the difference `R_c - R`, through the bound proton's
  isoscalar and isovector parts (in `NuclearPdf.IsospinDecomposition`,
  `isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208_f2LO_boundProton`).
  At leading order the structure function is affine in the densities
  (`QFT.Scattering.DIS.f2LO_lineMap`), so that of the nucleon average is the nucleon average of
  the structure functions (`f2LO_nucleonAverage`), that of the isoscalar average is the isoscalar
  average of the structure functions (`f2LO_isoscalarAverage`), and a nucleus made of unmodified
  free nucleons has isoscalar-corrected ratio one wherever its structure function does not vanish
  (`NuclearPdf.isoscalarCorrectedRatio_f2LO_eq_one`): the isospin asymmetry of the nucleus is
  removed by construction.
* For an isoscalar nucleus under bound isospin symmetry, the modification ratio against any
  reference with equal densities for a parton and its isospin partner is the same for the two
  partons (`NuclearPdf.IsospinDecomposition.modificationRatio_apply_eq_of_apply_eq`). In
  particular, with free neutron densities the isospin rotation of the free proton's, the ratio
  against the isoscalar average has `R_u^A = R_d^A`
  (`NuclearPdf.IsospinDecomposition.modificationRatio_isoscalarAverage_apply_eq`).

Beyond leading order the structure functions are convolutions of the densities, the gluon
included, with hard kernels, and the structure-function ratio is no longer an average of
modification ratios; that relation is not treated here.

## Main definitions

* `NuclearPdf.modificationRatio f fN i x Q2`: the modification ratio `f_i^A / f_i^N`.
* `structureFunctionRatio nuc F2A F2N x Q2`: the ratio `F₂^A(x / A, Q²) / (A F₂^N(x, Q²))`.
* `isoscalarCorrectedRatio nuc F2A F2p F2n x Q2`: the ratio `F₂^A(x / A, Q²) / (Z F₂^p + N F₂^n)`.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* M. Arneodo, *Nuclear effects in structure functions*, Phys. Rept. **240** (1994) 301, §2, for
  the structure-function ratio and the isoscalar correction.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles

namespace Parton
namespace PDF

open Nuclei Set QFT.Scattering.DIS

variable {Flavor : Type}

namespace NuclearPdf

variable {nuc : Nucleus} (f : NuclearPdf nuc Flavor)

/-! ### The modification ratio -/

/-- The *nuclear modification ratio* `R_i^A(x, Q²) = f_i^A(x, Q²) / f_i^N(x, Q²)` of flavour `i`
against the free-nucleon reference densities `fN`, at per-nucleon momentum fraction `x` and scale
`Q²`. The reference is part of the ratio: the free proton, the free neutron and their
`isoscalarAverage` give different ratios. Where `f_i^N(x, Q²) = 0` the ratio is `0`. -/
def modificationRatio (fN : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) : ℝ :=
  f.perNucleon i x Q2 / fN i x Q2

lemma modificationRatio_def (fN : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) :
    f.modificationRatio fN i x Q2 = f.perNucleon i x Q2 / fN i x Q2 :=
  (rfl)

variable {f} {fN : Pdf Flavor} {i : Flavor} {x Q2 : ℝ}

/-- Where the reference density does not vanish, the modification ratio is characterised by
`f_i^A = R f_i^N`. -/
lemma modificationRatio_eq_iff (h : fN i x Q2 ≠ 0) {r : ℝ} :
    f.modificationRatio fN i x Q2 = r ↔ f.perNucleon i x Q2 = r * fN i x Q2 :=
  div_eq_iff h

/-- Where the reference density does not vanish, `R_i^A f_i^N = f_i^A`. -/
lemma modificationRatio_mul_cancel (h : fN i x Q2 ≠ 0) :
    f.modificationRatio fN i x Q2 * fN i x Q2 = f.perNucleon i x Q2 :=
  div_mul_cancel₀ _ h

/-- The ratio of the nuclear densities to themselves is one wherever they do not vanish. -/
lemma modificationRatio_self (h : f.perNucleon i x Q2 ≠ 0) :
    f.modificationRatio f.perNucleon i x Q2 = 1 :=
  div_self h

/-- The modification ratio of a nucleus made of unmodified free nucleons is one wherever the
free-nucleon density does not vanish. -/
lemma modificationRatio_ofFreeNucleon (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (h : fN i x Q2 ≠ 0) : (ofFreeNucleon nuc fN hfN).modificationRatio fN i x Q2 = 1 := by
  rw [modificationRatio_def, ofFreeNucleon_perNucleon, div_self h]

/-- Where the reference density does not vanish, `R_i^A = 1 + δf_i^A / f_i^N`, with
`δf_i^A = f_i^A - f_i^N` the nuclear modification. -/
lemma modificationRatio_eq_one_add (hfN : ∀ i x Q2, x ∉ Ioc (0 : ℝ) 1 → fN i x Q2 = 0)
    (h : fN i x Q2 ≠ 0) :
    f.modificationRatio fN i x Q2 =
      1 + (f - ofFreeNucleon nuc fN hfN).modificationRatio fN i x Q2 := by
  simp only [modificationRatio_def, perNucleon_sub, ofFreeNucleon_perNucleon, Pi.sub_apply,
    sub_div, div_self h, add_sub_cancel]

/-- The modification ratio is zero where the reference density vanishes. -/
lemma modificationRatio_eq_zero_of_eq_zero (h : fN i x Q2 = 0) :
    f.modificationRatio fN i x Q2 = 0 := by
  rw [modificationRatio_def, h, div_zero]

/-- Where the nuclear density vanishes whenever the reference one does, `f_i^N (R_i^A - 1)` is
the difference `f_i^A - f_i^N` of the densities. -/
lemma mul_modificationRatio_sub_one (h : fN i x Q2 = 0 → f.perNucleon i x Q2 = 0) :
    fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) = f.perNucleon i x Q2 - fN i x Q2 := by
  rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
  · simp [h0, h h0]
  · rw [mul_sub, mul_comm, modificationRatio_mul_cancel h0, mul_one]

/-- Where the nuclear density is non-negative, `f_i^N (R_i^A - 1)` is at most the difference
`f_i^A - f_i^N` of the densities: the two differ only where `f_i^N` vanishes and the ratio is set
to zero. -/
lemma mul_modificationRatio_sub_one_le (h : 0 ≤ f.perNucleon i x Q2) :
    fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤ f.perNucleon i x Q2 - fN i x Q2 := by
  rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
  · simpa [h0] using h
  · rw [mul_modificationRatio_sub_one fun h' => absurd h' h0]

/-- A modification ratio above one of a non-negative nuclear density forces a positive reference
density. -/
lemma pos_of_one_lt_modificationRatio (h : 0 ≤ f.perNucleon i x Q2)
    (hR : 1 < f.modificationRatio fN i x Q2) : 0 < fN i x Q2 := by
  rw [modificationRatio_def] at hR
  exact lt_of_not_ge fun hN => hR.not_ge ((div_nonpos_of_nonneg_of_nonpos h hN).trans zero_le_one)

/-- The modification ratio vanishes outside the support `(0, A]` of the nuclear densities. -/
lemma modificationRatio_eq_zero_of_notMem (hx : x ∉ Ioc (0 : ℝ) nuc.massNumber) :
    f.modificationRatio fN i x Q2 = 0 := by
  rw [modificationRatio_def, f.perNucleon_eq_zero_of_notMem i x Q2 hx, zero_div]

variable (f fN i x Q2)

/-- The modification ratio in terms of the per-nucleus densities,
`R_i^A(x, Q²) = F_i^A(x / A, Q²) / (A² f_i^N(x, Q²))`. -/
lemma modificationRatio_eq_perNucleus_div :
    f.modificationRatio fN i x Q2 =
      f.perNucleus i (x / nuc.massNumber) Q2 / ((nuc.massNumber : ℝ) ^ 2 * fN i x Q2) := by
  rw [modificationRatio_def, f.perNucleon_eq_perNucleus_div, div_div]

/-- **The inverse ratio is affine in the reference.** Against the point
`(1 - t) n + t p` of the segment from `n` to `p`,
`1 / R^{(1 - t) n + t p} = (1 - t) / R^n + t / R^p`. This covers the nucleon average
(`nucleonAverage_eq_lineMap`). -/
theorem inv_modificationRatio_lineMap (p n : Pdf Flavor) (t : ℝ) :
    (f.modificationRatio (AffineMap.lineMap n p t) i x Q2)⁻¹ =
      (1 - t) * (f.modificationRatio n i x Q2)⁻¹ + t * (f.modificationRatio p i x Q2)⁻¹ := by
  simp only [modificationRatio_def, inv_div, AffineMap.lineMap_apply_module, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **The isoscalar ratio is the harmonic mean of the proton and neutron ratios**:
`1 / R^{(p+n)/2} = (1 / R^p + 1 / R^n) / 2`. -/
theorem inv_modificationRatio_isoscalarAverage (p n : Pdf Flavor) :
    (f.modificationRatio (isoscalarAverage p n) i x Q2)⁻¹ =
      ((f.modificationRatio p i x Q2)⁻¹ + (f.modificationRatio n i x Q2)⁻¹) / 2 := by
  rw [isoscalarAverage_def, ← lineMap_inv_two, inv_modificationRatio_lineMap]
  ring

namespace IsospinDecomposition

variable {f} {d : f.IsospinDecomposition} {τ : Flavor → Flavor}

/-- **For an isoscalar nucleus the ratio against an isospin-symmetric reference is
isospin-symmetric.** Under bound isospin symmetry for an involution `τ`, an isoscalar nucleus,
measured against any reference whose densities of a parton `i` and of its isospin partner `τ i`
agree at `(x, Q²)`, has there the same modification ratio for the two partons. -/
theorem modificationRatio_apply_eq_of_apply_eq (h : d.BoundIsospinSymmetry τ)
    (hτ : Function.Involutive τ) (hnuc : nuc.IsIsoscalar) {fN : Pdf Flavor} {i : Flavor}
    {x Q2 : ℝ} (hN : fN (τ i) x Q2 = fN i x Q2) :
    f.modificationRatio fN (τ i) x Q2 = f.modificationRatio fN i x Q2 := by
  rw [modificationRatio_def, modificationRatio_def, hN,
    perNucleon_apply_eq_of_isIsoscalar h hτ hnuc]

/-- **For an isoscalar nucleus the isoscalar ratio is isospin-symmetric.** Under bound isospin
symmetry for an involution `τ`, an isoscalar nucleus, measured against the isoscalar average of free
nucleons related by the same rotation, has the same modification ratio for a parton and its isospin
partner; with `τ` the exchange of up and down, `R_u^A = R_d^A`. -/
theorem modificationRatio_isoscalarAverage_apply_eq (h : d.BoundIsospinSymmetry τ)
    (hτ : Function.Involutive τ) (hnuc : nuc.IsIsoscalar) (p : Pdf Flavor) (i : Flavor)
    (x Q2 : ℝ) :
    f.modificationRatio (isoscalarAverage p (comap τ p)) (τ i) x Q2 =
      f.modificationRatio (isoscalarAverage p (comap τ p)) i x Q2 :=
  modificationRatio_apply_eq_of_apply_eq h hτ hnuc <| by
    rw [← comap_apply τ (isoscalarAverage p (comap τ p)) i x Q2,
      comap_isoscalarAverage_comap_self hτ p]

end IsospinDecomposition

/-! ### The weighted deviation of a modification ratio -/

section Deviation

open MeasureTheory

variable (w : ℝ → ℝ)

/-- At every `x`, the weighted deviation `w f_i^N (R_i^A - 1)` of a modification ratio equals
`w f_i^N ((w f_i^A) / (w f_i^N) - 1)`, a form built from the two weighted densities. -/
private lemma mul_modificationRatio_sub_one_eq_div (x : ℝ) :
    w x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) =
      w x * fN i x Q2 * (w x * f.perNucleon i x Q2 / (w x * fN i x Q2) - 1) := by
  rcases eq_or_ne (w x) 0 with hw | hw
  · simp [hw]
  · rw [mul_div_mul_left _ _ hw, modificationRatio_def]

variable {f fN i Q2 w}

/-- The weighted deviation `w f_i^N (R_i^A - 1)` of a modification ratio is integrable on every
interval on which both weighted densities `w f_i^A` and `w f_i^N` are. -/
theorem intervalIntegrable_mul_modificationRatio_sub_one {a b : ℝ}
    (hA : IntervalIntegrable (fun x => w x * f.perNucleon i x Q2) volume a b)
    (hN : IntervalIntegrable (fun x => w x * fN i x Q2) volume a b) :
    IntervalIntegrable (fun x => w x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1))
      volume a b := by
  refine (hA.norm.add hN.norm).mono_fun' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · -- Measurability, from the quotient form of the integrand.
    simp_rw [mul_modificationRatio_sub_one_eq_div f fN i Q2 w]
    have hA' := hA.def'.aestronglyMeasurable.aemeasurable
    have hN' := hN.def'.aestronglyMeasurable.aemeasurable
    exact (hN'.mul ((hA'.div hN').sub_const 1)).aestronglyMeasurable
  · -- The bound `|w f^N (R - 1)| ≤ |w f^A| + |w f^N|`.
    rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
    · simp only [h0, mul_zero, zero_mul, norm_zero]
      positivity
    · -- Beta-reduce both sides of the bound before rewriting.
      dsimp only
      rw [mul_assoc, mul_modificationRatio_sub_one fun h' => absurd h' h0, mul_sub]
      exact norm_sub_le _ _

/-- **The weighted deviation of a modification ratio.** If the weighted nuclear density `w f_i^A`
vanishes almost everywhere on the zero set of the reference density, the integral of
`w f_i^N (R_i^A - 1)` is the difference `∫ w f_i^A - ∫ w f_i^N` of the weighted integrals of the
flavour in the nucleus and in the reference. The weight `x` compares momenta, the weight `1`
numbers of partons. -/
theorem integral_mul_modificationRatio_sub_one {a b : ℝ}
    (hA : IntervalIntegrable (fun x => w x * f.perNucleon i x Q2) volume a b)
    (hN : IntervalIntegrable (fun x => w x * fN i x Q2) volume a b)
    (h : ∀ᵐ x ∂volume.restrict (uIoc a b), fN i x Q2 = 0 → w x * f.perNucleon i x Q2 = 0) :
    ∫ x in a..b, w x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) =
      (∫ x in a..b, w x * f.perNucleon i x Q2) - ∫ x in a..b, w x * fN i x Q2 := by
  rw [← intervalIntegral.integral_sub hA hN]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  filter_upwards [h] with x hx
  rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
  · simp [h0, hx h0]
  · rw [mul_assoc, mul_modificationRatio_sub_one fun h' => absurd h' h0, mul_sub]

/-- For a non-negative weighted nuclear density, the weighted deviation is bounded almost
everywhere by the difference of the weighted densities. -/
private lemma ae_mul_modificationRatio_sub_one_le {a b : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ w x * f.perNucleon i x Q2) :
    ∀ᵐ x ∂volume.restrict (Ioc a b),
      w x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤
        w x * f.perNucleon i x Q2 - w x * fN i x Q2 := by
  filter_upwards [h] with x hx
  rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
  · simpa [h0] using hx
  · rw [mul_assoc, mul_modificationRatio_sub_one fun h' => absurd h' h0, mul_sub]

/-- Where the weighted nuclear density `w f_i^A` is non-negative almost everywhere on `(a, b]`,
the integral of `w f_i^N (R_i^A - 1)` over `(a, b]` is at most the difference
`∫_a^b w f_i^A - ∫_a^b w f_i^N` of the weighted integrals. -/
theorem integral_mul_modificationRatio_sub_one_le {a b : ℝ} (hab : a ≤ b)
    (hA : IntervalIntegrable (fun x => w x * f.perNucleon i x Q2) volume a b)
    (hN : IntervalIntegrable (fun x => w x * fN i x Q2) volume a b)
    (h : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ w x * f.perNucleon i x Q2) :
    ∫ x in a..b, w x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1) ≤
      (∫ x in a..b, w x * f.perNucleon i x Q2) - ∫ x in a..b, w x * fN i x Q2 := by
  rw [← intervalIntegral.integral_sub hA hN, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_mono_ae (intervalIntegrable_mul_modificationRatio_sub_one hA hN).1
    (hA.sub hN).1 (ae_mul_modificationRatio_sub_one_le h)

/-- Equality in the weighted deviation bound holds precisely when the weighted nuclear density
vanishes almost everywhere where the reference density vanishes in `(a, b]`. -/
theorem integral_mul_modificationRatio_sub_one_eq_iff {a b : ℝ} (hab : a ≤ b)
    (hA : IntervalIntegrable (fun x => w x * f.perNucleon i x Q2) volume a b)
    (hN : IntervalIntegrable (fun x => w x * fN i x Q2) volume a b)
    (h : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ w x * f.perNucleon i x Q2) :
    (∫ x in a..b, w x * fN i x Q2 * (f.modificationRatio fN i x Q2 - 1)) =
      (∫ x in a..b, w x * f.perNucleon i x Q2) - (∫ x in a..b, w x * fN i x Q2) ↔
    ∀ᵐ x ∂volume.restrict (Ioc a b), fN i x Q2 = 0 → w x * f.perNucleon i x Q2 = 0 := by
  rw [← intervalIntegral.integral_sub hA hN, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  rw [integral_eq_iff_of_ae_le (intervalIntegrable_mul_modificationRatio_sub_one hA hN).1
    (hA.sub hN).1 (ae_mul_modificationRatio_sub_one_le h)]
  constructor
  · intro he
    filter_upwards [he] with x hx h0
    simpa [h0] using hx.symm
  · intro he
    filter_upwards [he] with x hx
    rcases eq_or_ne (fN i x Q2) 0 with h0 | h0
    · simp [h0, hx h0]
    · rw [mul_assoc, mul_modificationRatio_sub_one fun h' => absurd h' h0, mul_sub]

end Deviation

end NuclearPdf

/-! ### The structure-function ratio -/

/-- The *structure-function ratio* `R_{F₂}^A(x, Q²) = F₂^A(x / A, Q²) / (A F₂^N(x, Q²))` of a
nucleus with mass number `A`. Here `F2A` is the structure function of the whole nucleus, a function
of the momentum fraction `x_A = x / A` relative to the nuclear momentum, `F2N` is the structure
function of the free-nucleon reference, and `x` is the per-nucleon momentum fraction. -/
def structureFunctionRatio (nuc : Nucleus) (F2A F2N : ℝ → ℝ → ℝ) (x Q2 : ℝ) : ℝ :=
  F2A (x / nuc.massNumber) Q2 / (nuc.massNumber * F2N x Q2)

lemma structureFunctionRatio_def (nuc : Nucleus) (F2A F2N : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    structureFunctionRatio nuc F2A F2N x Q2 =
      F2A (x / nuc.massNumber) Q2 / (nuc.massNumber * F2N x Q2) :=
  (rfl)

/-- For a free nucleon, `A = 1`, the ratio of a structure function to itself is one wherever it
does not vanish. -/
lemma structureFunctionRatio_self_of_massNumber_eq_one {nuc : Nucleus} (h : nuc.massNumber = 1)
    {F : ℝ → ℝ → ℝ} {x Q2 : ℝ} (hF : F x Q2 ≠ 0) : structureFunctionRatio nuc F F x Q2 = 1 := by
  rw [structureFunctionRatio_def, h, Nat.cast_one, div_one, one_mul, div_self hF]

variable {nuc : Nucleus} {F2A F2N : ℝ → ℝ → ℝ} {x Q2 : ℝ}

/-- Where the reference structure function does not vanish, the structure-function ratio is
characterised by `F₂^A(x / A) = R A F₂^N(x)`. -/
lemma structureFunctionRatio_eq_iff (h : F2N x Q2 ≠ 0) {r : ℝ} :
    structureFunctionRatio nuc F2A F2N x Q2 = r ↔
      F2A (x / nuc.massNumber) Q2 = r * (nuc.massNumber * F2N x Q2) :=
  div_eq_iff (mul_ne_zero (by simp) h)

/-- Where the reference structure function does not vanish, `R A F₂^N(x) = F₂^A(x / A)`. -/
lemma structureFunctionRatio_mul_cancel (h : F2N x Q2 ≠ 0) :
    structureFunctionRatio nuc F2A F2N x Q2 * (nuc.massNumber * F2N x Q2) =
      F2A (x / nuc.massNumber) Q2 :=
  div_mul_cancel₀ _ (mul_ne_zero (by simp) h)

/-- The structure-function ratio is zero where the reference structure function vanishes. -/
lemma structureFunctionRatio_eq_zero_of_eq_zero (h : F2N x Q2 = 0) :
    structureFunctionRatio nuc F2A F2N x Q2 = 0 := by
  rw [structureFunctionRatio_def, h, mul_zero, div_zero]

/-- Where the nuclear structure function does not vanish, two references give the same
structure-function ratio exactly when they agree at that point. -/
lemma structureFunctionRatio_right_inj {G H : ℝ → ℝ → ℝ} (hA : F2A (x / nuc.massNumber) Q2 ≠ 0) :
    structureFunctionRatio nuc F2A G x Q2 = structureFunctionRatio nuc F2A H x Q2 ↔
      G x Q2 = H x Q2 := by
  rw [structureFunctionRatio_def, structureFunctionRatio_def]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  -- Divide the nonzero numerator by both sides to recover `A G = A H`.
  simpa [hA] using congrArg (F2A (x / nuc.massNumber) Q2 / ·) h

/-! ### The isoscalar-corrected ratio -/

/-- The *isoscalar-corrected ratio*: the structure-function ratio with the free-nucleon reference
replaced by the isospin content of the nucleus itself, the `nucleonAverage` `(Z F₂^p + N F₂^n) / A`,
so that it equals `F₂^A(x / A, Q²) / (Z F₂^p(x, Q²) + N F₂^n(x, Q²))`
(`isoscalarCorrectedRatio_eq_div`). -/
def isoscalarCorrectedRatio (nuc : Nucleus) (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) : ℝ :=
  structureFunctionRatio nuc F2A (nucleonAverage nuc F2p F2n) x Q2

lemma isoscalarCorrectedRatio_def (nuc : Nucleus) (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 =
      structureFunctionRatio nuc F2A (nucleonAverage nuc F2p F2n) x Q2 :=
  (rfl)

lemma isoscalarCorrectedRatio_eq_div (nuc : Nucleus) (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 =
      F2A (x / nuc.massNumber) Q2 /
        (nuc.protonNumber * F2p x Q2 + nuc.neutronNumber * F2n x Q2) := by
  simp [isoscalarCorrectedRatio_def, structureFunctionRatio_def]
  field_simp

/-- If the nucleus is isoscalar or the free proton and neutron structure functions agree at a
point, there the isoscalar-corrected ratio is the ratio against the isoscalar average
`(F₂^p + F₂^n) / 2` of the free-nucleon structure functions. -/
lemma isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_of_isIsoscalar_or_eq
    {nuc : Nucleus} {F2A F2p F2n : ℝ → ℝ → ℝ} {x Q2 : ℝ}
    (h : nuc.IsIsoscalar ∨ F2p x Q2 = F2n x Q2) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 =
      structureFunctionRatio nuc F2A (isoscalarAverage F2p F2n) x Q2 := by
  simp only [isoscalarCorrectedRatio_def, structureFunctionRatio_def, pi_nucleonAverage_apply,
    pi_isoscalarAverage_apply, nucleonAverage_eq_isoscalarAverage_iff.2 h]

/-- **When the isoscalar correction does nothing.** Where the nuclear structure function does not
vanish, the isoscalar-corrected ratio equals the ratio against the isoscalar average
`(F₂^p + F₂^n) / 2` of the free-nucleon structure functions exactly when the nucleus is isoscalar
or the free proton and neutron structure functions agree at that point. -/
theorem isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_iff {nuc : Nucleus}
    {F2A F2p F2n : ℝ → ℝ → ℝ} {x Q2 : ℝ} (hA : F2A (x / nuc.massNumber) Q2 ≠ 0) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 =
        structureFunctionRatio nuc F2A (isoscalarAverage F2p F2n) x Q2 ↔
      nuc.IsIsoscalar ∨ F2p x Q2 = F2n x Q2 := by
  rw [isoscalarCorrectedRatio_def, structureFunctionRatio_right_inj hA, pi_nucleonAverage_apply,
    pi_nucleonAverage_apply, pi_isoscalarAverage_apply, pi_isoscalarAverage_apply,
    nucleonAverage_eq_isoscalarAverage_iff]

/-- For lead-208 the isoscalar-corrected ratio differs from the ratio against the isoscalar average
of the free-nucleon structure functions wherever the nuclear structure function does not vanish and
the free proton and neutron structure functions differ. -/
theorem isoscalarCorrectedRatio_lead208_ne {F2A F2p F2n : ℝ → ℝ → ℝ} {x Q2 : ℝ}
    (hA : F2A (x / 208) Q2 ≠ 0) (hne : F2p x Q2 ≠ F2n x Q2) :
    isoscalarCorrectedRatio Nucleus.lead208 F2A F2p F2n x Q2 ≠
      structureFunctionRatio Nucleus.lead208 F2A (isoscalarAverage F2p F2n) x Q2 := by
  rw [Ne, isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_iff
    (by simpa using hA)]
  exact not_or.2 ⟨Nucleus.not_isIsoscalar_lead208, hne⟩

/-- The inverse structure-function ratio is `A F₂^N(x, Q²) / F₂^A(x / A, Q²)`. -/
lemma inv_structureFunctionRatio (nuc : Nucleus) (F2A F2N : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    (structureFunctionRatio nuc F2A F2N x Q2)⁻¹ =
      nuc.massNumber * F2N x Q2 / F2A (x / nuc.massNumber) Q2 := by
  rw [structureFunctionRatio_def, inv_div]

/-- **The isoscalar correction in closed form, inverse form.** The inverse isoscalar-corrected
ratio and the inverse ratio against the isoscalar average `(F₂^p + F₂^n) / 2` differ by
`(Z - N) (F₂^p - F₂^n) / (2 F₂^A)`, with no hypothesis. -/
theorem inv_isoscalarCorrectedRatio_sub_inv_structureFunctionRatio_isoscalarAverage
    (nuc : Nucleus) (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    (isoscalarCorrectedRatio nuc F2A F2p F2n x Q2)⁻¹ -
        (structureFunctionRatio nuc F2A (isoscalarAverage F2p F2n) x Q2)⁻¹ =
      (nuc.protonNumber - nuc.neutronNumber) * (F2p x Q2 - F2n x Q2) /
        (2 * F2A (x / nuc.massNumber) Q2) := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  rw [isoscalarCorrectedRatio_def, inv_structureFunctionRatio, inv_structureFunctionRatio,
    ← sub_div, ← mul_sub]
  simp only [pi_nucleonAverage_apply, pi_isoscalarAverage_apply]
  rw [nucleonAverage_sub_isoscalarAverage, smul_eq_mul]
  field_simp

/-- **The isoscalar correction in closed form.** Where `Z F₂^p + N F₂^n` and `F₂^p + F₂^n` do not
vanish, the isoscalar-corrected ratio `R_c` differs from the ratio against the isoscalar average
`(F₂^p + F₂^n) / 2` by
`R_c - R = ((N - Z) / A) ((F₂^p - F₂^n) / (F₂^p + F₂^n)) R_c`:
the relative neutron excess of the nucleus times the proton-neutron asymmetry of the free
structure functions. -/
theorem isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage {nuc : Nucleus}
    {F2A F2p F2n : ℝ → ℝ → ℝ} {x Q2 : ℝ}
    (hc : nuc.protonNumber * F2p x Q2 + nuc.neutronNumber * F2n x Q2 ≠ 0)
    (hr : F2p x Q2 + F2n x Q2 ≠ 0) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 -
        structureFunctionRatio nuc F2A (isoscalarAverage F2p F2n) x Q2 =
      (nuc.neutronNumber - nuc.protonNumber) / nuc.massNumber *
          ((F2p x Q2 - F2n x Q2) / (F2p x Q2 + F2n x Q2)) *
        isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  rw [isoscalarCorrectedRatio_eq_div, structureFunctionRatio_def]
  simp only [pi_isoscalarAverage_apply, isoscalarAverage_eq_div]
  rw [Nucleus.cast_neutronNumber] at hc ⊢
  field_simp
  ring

/-- **Lead-208.** With `Z = 82` and `N = 126`, the relative neutron excess is `11 / 52`: where
`82 F₂^p + 126 F₂^n` and `F₂^p + F₂^n` do not vanish, the isoscalar-corrected ratio `R_c` and the
ratio `R` against the isoscalar average differ by
`R_c - R = (11 / 52) ((F₂^p - F₂^n) / (F₂^p + F₂^n)) R_c`. -/
theorem isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208
    {F2A F2p F2n : ℝ → ℝ → ℝ} {x Q2 : ℝ} (hc : 82 * F2p x Q2 + 126 * F2n x Q2 ≠ 0)
    (hr : F2p x Q2 + F2n x Q2 ≠ 0) :
    isoscalarCorrectedRatio Nucleus.lead208 F2A F2p F2n x Q2 -
        structureFunctionRatio Nucleus.lead208 F2A (isoscalarAverage F2p F2n) x Q2 =
      11 / 52 * ((F2p x Q2 - F2n x Q2) / (F2p x Q2 + F2n x Q2)) *
        isoscalarCorrectedRatio Nucleus.lead208 F2A F2p F2n x Q2 := by
  rw [isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage (by simpa using hc) hr]
  norm_num

/-! ### Leading order -/

section f2LO

variable [Fintype Flavor] (e : Flavor → ℝ) {nuc : Nucleus}

/-- At leading order the structure function of the nucleon average is the nucleon average of the
structure functions, `F₂[(Z p + N n) / A] = (Z F₂[p] + N F₂[n]) / A`. -/
lemma f2LO_nucleonAverage (p n : Pdf Flavor) :
    f2LO e (nucleonAverage nuc p n) = nucleonAverage nuc (f2LO e p) (f2LO e n) := by
  rw [nucleonAverage_eq_lineMap, nucleonAverage_eq_lineMap, f2LO_lineMap]

/-- At leading order the structure function of the isoscalar average is the isoscalar average of
the structure functions, `F₂[(p + n) / 2] = (F₂[p] + F₂[n]) / 2`. -/
lemma f2LO_isoscalarAverage (p n : Pdf Flavor) :
    f2LO e (isoscalarAverage p n) = isoscalarAverage (f2LO e p) (f2LO e n) := by
  simp only [isoscalarAverage_def, ← lineMap_inv_two, f2LO_lineMap]

end f2LO

section lead208

open Parton.LightFlavor

/-- **The lead-208 isoscalar correction at leading order.** Take the free neutron to be the isospin
conjugate of the free proton, `q^n = isospinConj u d q^p`, with the light-quark charges, so that
`F₂^p - F₂^n = (x / 3) (q_u - q_d)`. Where `82 F₂^p + 126 F₂^n` and `F₂^p + F₂^n` do not vanish,
the isoscalar-corrected ratio `R_c` of lead-208 and the ratio `R` against the isoscalar average
differ by `R_c - R = (11 / 156) (x (q_u - q_d) / (F₂^p + F₂^n)) R_c`. The nuclear structure
function `F2A` is arbitrary. -/
theorem isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208_f2LO
    {F2A : ℝ → ℝ → ℝ} {q : Pdf LightFlavor} {x Q2 : ℝ}
    (hc : 82 * f2LO charge q x Q2 + 126 * f2LO charge (isospinConj u d q) x Q2 ≠ 0)
    (hr : f2LO charge q x Q2 + f2LO charge (isospinConj u d q) x Q2 ≠ 0) :
    isoscalarCorrectedRatio Nucleus.lead208 F2A (f2LO charge q)
          (f2LO charge (isospinConj u d q)) x Q2 -
        structureFunctionRatio Nucleus.lead208 F2A
          (isoscalarAverage (f2LO charge q) (f2LO charge (isospinConj u d q))) x Q2 =
      11 / 156 * (x * (q u x Q2 - q d x Q2) /
          (f2LO charge q x Q2 + f2LO charge (isospinConj u d q) x Q2)) *
        isoscalarCorrectedRatio Nucleus.lead208 F2A (f2LO charge q)
          (f2LO charge (isospinConj u d q)) x Q2 := by
  rw [isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208 hc hr,
    f2LO_lightFlavorCharge_sub_f2LO_lightFlavorCharge_isospinConj]
  ring

end lead208

namespace NuclearPdf

variable [Fintype Flavor] {nuc : Nucleus} (f : NuclearPdf nuc Flavor) (e : Flavor → ℝ)

/-- **The per-nucleus structure function is `A` times the per-nucleon one.** At leading order,
`F₂^A(x / A, Q²) = A F₂^{A, per nucleon}(x, Q²)`, the factor `A²` of the per-nucleus densities
being reduced by the factor `x_A = x / A` of `F₂`. -/
lemma f2LO_perNucleus_div (x Q2 : ℝ) :
    f2LO e f.perNucleus (x / nuc.massNumber) Q2 = nuc.massNumber * f2LO e f.perNucleon x Q2 := by
  have hM : (nuc.massNumber : ℝ) ≠ 0 := Nat.cast_ne_zero.2 nuc.massNumber_ne_zero
  simp only [f2LO_def, perNucleus_apply, mul_div_cancel₀ x hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- At leading order the structure-function ratio is the ratio of the per-nucleon structure
functions of the nucleus and of the reference. -/
theorem structureFunctionRatio_f2LO (fN : Pdf Flavor) (x Q2 : ℝ) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 =
      f2LO e f.perNucleon x Q2 / f2LO e fN x Q2 := by
  rw [structureFunctionRatio_def, f2LO_perNucleus_div,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 nuc.massNumber_ne_zero)]

variable {f e} {fN : Pdf Flavor} {x Q2 : ℝ}

/-- **The structure-function ratio is a charge-weighted average of the modification ratios.** At
leading order, if the reference densities do not vanish on the charged flavours, `R_{F₂}^A` is the
`Finset.centerMass` of the modification ratios `R_i^A` with weights `e_i² f_i^N`. -/
theorem structureFunctionRatio_f2LO_eq_centerMass (hN : ∀ i, e i ≠ 0 → fN i x Q2 ≠ 0) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 =
      Finset.univ.centerMass (fun i => e i ^ 2 * fN i x Q2)
        (fun i => f.modificationRatio fN i x Q2) := by
  -- At `x = 0` both sides vanish: `F₂` carries a factor `x`, and `0` is outside the support.
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : ∀ i, f.modificationRatio fN i 0 Q2 = 0 := fun i =>
      modificationRatio_eq_zero_of_notMem (by simp)
    simp [structureFunctionRatio_f2LO, f2LO_def, Finset.centerMass, h0]
  rw [structureFunctionRatio_f2LO, f2LO_def, f2LO_def, mul_div_mul_left _ _ hx, Finset.centerMass,
    smul_eq_mul, ← div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : e i = 0
  · simp [he]
  · rw [smul_eq_mul, mul_assoc, mul_comm (fN i x Q2), modificationRatio_mul_cancel (hN i he)]

/-- At leading order, where the reference densities do not vanish on the charged flavours and the
total weight `∑ e_i² f_i^N` is nonzero, if every charged flavour has the same modification ratio
`r`, so does the structure function. -/
theorem structureFunctionRatio_f2LO_of_forall_modificationRatio_eq {r : ℝ}
    (hN : ∀ i, e i ≠ 0 → fN i x Q2 ≠ 0) (hsum : ∑ i, e i ^ 2 * fN i x Q2 ≠ 0)
    (hr : ∀ i, e i ≠ 0 → f.modificationRatio fN i x Q2 = r) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 = r := by
  rw [structureFunctionRatio_f2LO_eq_centerMass hN,
    Finset.centerMass_congr_fun (z' := Function.const _ r)
      fun i _ hi => hr i fun he => hi (by simp [he]),
    Finset.centerMass_const hsum]

/-- **The structure-function ratio lies in every convex set containing the charged-flavour
modification ratios.** At leading order, with positive reference densities on the charged flavours,
at least one of which exists, if every charged-flavour modification ratio lies in a convex set `s`,
so does the structure-function ratio. -/
theorem structureFunctionRatio_f2LO_mem {s : Set ℝ} (hs : Convex ℝ s)
    (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2) (he : ∃ i, e i ≠ 0)
    (hr : ∀ i, e i ≠ 0 → f.modificationRatio fN i x Q2 ∈ s) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 ∈ s := by
  classical
  -- Each weight `e_i² f_i^N` is nonnegative, and nonzero only on charged flavours.
  have hw : ∀ i, 0 ≤ e i ^ 2 * fN i x Q2 := fun i => by
    by_cases hi : e i = 0
    · simp [hi]
    · exact mul_nonneg (sq_nonneg _) (hN i hi).le
  have hc : ∀ i, e i ^ 2 * fN i x Q2 ≠ 0 → e i ≠ 0 := fun i hi he => hi (by simp [he])
  obtain ⟨j, hj⟩ := he
  rw [structureFunctionRatio_f2LO_eq_centerMass fun i hi => (hN i hi).ne',
    ← Finset.centerMass_filter_ne_zero]
  refine hs.centerMass_mem (fun i _ => hw i) ?_ fun i hi => hr i (hc i (Finset.mem_filter.1 hi).2)
  rw [Finset.sum_filter_ne_zero]
  exact Finset.sum_pos' (fun i _ => hw i) ⟨j, Finset.mem_univ _, mul_pos (by positivity) (hN j hj)⟩

/-- **Suppression in every charged flavour is suppression of the structure function.** At leading
order, with positive reference densities on the charged flavours, at least one of which exists, if
every charged-flavour modification ratio is at most `r`, so is the structure-function ratio. -/
theorem structureFunctionRatio_f2LO_le {r : ℝ} (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → f.modificationRatio fN i x Q2 ≤ r) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 ≤ r :=
  structureFunctionRatio_f2LO_mem (convex_Iic r) hN he hr

/-- At leading order, with positive reference densities on the charged flavours, at least one of
which exists, if every charged-flavour modification ratio is at least `r`, so is the
structure-function ratio. -/
theorem le_structureFunctionRatio_f2LO {r : ℝ} (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → r ≤ f.modificationRatio fN i x Q2) :
    r ≤ structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 :=
  structureFunctionRatio_f2LO_mem (convex_Ici r) hN he hr

/-- At leading order, with positive reference densities on the charged flavours, at least one of
which exists, if every charged-flavour modification ratio is below `r`, so is the
structure-function ratio. -/
theorem structureFunctionRatio_f2LO_lt {r : ℝ} (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → f.modificationRatio fN i x Q2 < r) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 < r :=
  structureFunctionRatio_f2LO_mem (convex_Iio r) hN he hr

/-- At leading order, with positive reference densities on the charged flavours, at least one of
which exists, if every charged-flavour modification ratio is above `r`, so is the
structure-function ratio. -/
theorem lt_structureFunctionRatio_f2LO {r : ℝ} (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → r < f.modificationRatio fN i x Q2) :
    r < structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 :=
  structureFunctionRatio_f2LO_mem (convex_Ioi r) hN he hr

variable (f e)

/-- At leading order the isoscalar-corrected ratio is the ratio of the per-nucleon structure
function of the nucleus to that of the nucleon average of the free proton and neutron. -/
theorem isoscalarCorrectedRatio_f2LO (p n : Pdf Flavor) (x Q2 : ℝ) :
    isoscalarCorrectedRatio nuc (f2LO e f.perNucleus) (f2LO e p) (f2LO e n) x Q2 =
      f2LO e f.perNucleon x Q2 / f2LO e (nucleonAverage nuc p n) x Q2 := by
  rw [isoscalarCorrectedRatio_def, ← f2LO_nucleonAverage]
  exact structureFunctionRatio_f2LO f e _ x Q2

variable {f e}

/-- **The isoscalar correction removes the isospin asymmetry.** At leading order, a nucleus whose
densities at `(x, Q²)` are those of `Z` free protons and `N` free neutrons, with no nuclear
modification, has isoscalar-corrected ratio one wherever its structure function does not vanish,
whatever `Z` and `N`. -/
theorem isoscalarCorrectedRatio_f2LO_eq_one {p n : Pdf Flavor}
    (hf : ∀ i, f.perNucleon i x Q2 = nucleonAverage nuc p n i x Q2)
    (h0 : f2LO e f.perNucleon x Q2 ≠ 0) :
    isoscalarCorrectedRatio nuc (f2LO e f.perNucleus) (f2LO e p) (f2LO e n) x Q2 = 1 := by
  have hF : f2LO e f.perNucleon x Q2 = f2LO e (nucleonAverage nuc p n) x Q2 := by
    simp only [f2LO_def, hf]
  rw [isoscalarCorrectedRatio_f2LO, ← hF, div_self h0]

namespace IsospinDecomposition

/-- **The nuclear structure function from the bound proton.** At leading order, under bound isospin
symmetry for the isospin involution `swap u d`, the per-nucleon structure function `F₂[f^A]` of the
nucleus, which is `F₂^A(x / A, Q²) / A` (`f2LO_perNucleus_div`), is the isoscalar average of the
bound-nucleon structure functions plus the proton excess times their isovector difference:
`F₂[f^A] = (F₂^{p/A} + F₂^{n/A}) / 2 + ((Z - N) / (2 A)) x (e_u² - e_d²) (f_u^{p/A} - f_d^{p/A})`,
where the bound neutron is the isospin conjugate of the bound proton. -/
theorem f2LO_perNucleon_of_boundIsospinSymmetry [DecidableEq Flavor] {D : f.IsospinDecomposition}
    {u d : Flavor} (h : D.BoundIsospinSymmetry (Equiv.swap u d)) (x Q2 : ℝ) :
    f2LO e f.perNucleon x Q2 =
      isoscalarAverage (f2LO e D.boundProton) (f2LO e (isospinConj u d D.boundProton)) x Q2 +
        (nuc.protonNumber - nuc.neutronNumber) / (2 * nuc.massNumber) *
          (x * (e u ^ 2 - e d ^ 2) * (D.boundProton u x Q2 - D.boundProton d x Q2)) := by
  have hsub := nucleonAverage_sub_isoscalarAverage nuc (f2LO e D.boundProton x Q2)
    (f2LO e (isospinConj u d D.boundProton) x Q2)
  rw [smul_eq_mul, f2LO_sub_f2LO_isospinConj] at hsub
  rw [perNucleon_eq_of_boundIsospinSymmetry h, ← isospinConj_eq_comap, f2LO_nucleonAverage]
  simp only [pi_nucleonAverage_apply, pi_isoscalarAverage_apply]
  linear_combination hsub

end IsospinDecomposition

end NuclearPdf

section lead208

open Parton.LightFlavor

namespace NuclearPdf.IsospinDecomposition

/-- **The lead-208 isoscalar correction through the isospin decomposition.** Let `f` be the
light-flavour densities of lead-208 with an isospin decomposition `D` satisfying bound isospin
symmetry for `swap u d`, take the free neutron to be the isospin conjugate of the free proton `q`,
and use the light-quark charges and the leading-order nuclear structure function. Where
`82 F₂^p + 126 F₂^n` and `F₂^p + F₂^n` do not vanish, the isoscalar-corrected ratio `R_c` and the
ratio `R` against the isoscalar average differ by
`R_c - R = (11 / 156) (x (q_u - q_d) / (F₂^p + F₂^n)) R_c`. Here `R_c` is given by the bound
proton's isoscalar and isovector parts,
`R_c = 208 ((F₂^{p/A} + F₂^{n/A}) / 2 - (11 / 312) x (f_u^{p/A} - f_d^{p/A}))
  / (82 F₂^p + 126 F₂^n)`,
with `F₂^{n/A}` the structure function of the isospin conjugate of the bound proton. -/
theorem isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208_f2LO_boundProton
    {f : NuclearPdf Nucleus.lead208 LightFlavor} {D : f.IsospinDecomposition}
    (h : D.BoundIsospinSymmetry (Equiv.swap u d)) {q : Pdf LightFlavor} {x Q2 : ℝ}
    (hc : 82 * f2LO charge q x Q2 + 126 * f2LO charge (isospinConj u d q) x Q2 ≠ 0)
    (hr : f2LO charge q x Q2 + f2LO charge (isospinConj u d q) x Q2 ≠ 0) :
    isoscalarCorrectedRatio Nucleus.lead208 (f2LO charge f.perNucleus) (f2LO charge q)
          (f2LO charge (isospinConj u d q)) x Q2 -
        structureFunctionRatio Nucleus.lead208 (f2LO charge f.perNucleus)
          (isoscalarAverage (f2LO charge q) (f2LO charge (isospinConj u d q))) x Q2 =
      11 / 156 * (x * (q u x Q2 - q d x Q2) /
          (f2LO charge q x Q2 + f2LO charge (isospinConj u d q) x Q2)) *
        (208 * (isoscalarAverage (f2LO charge D.boundProton)
              (f2LO charge (isospinConj u d D.boundProton)) x Q2 -
            11 / 312 * x * (D.boundProton u x Q2 - D.boundProton d x Q2)) /
          (82 * f2LO charge q x Q2 + 126 * f2LO charge (isospinConj u d q) x Q2)) := by
  rw [isoscalarCorrectedRatio_sub_structureFunctionRatio_isoscalarAverage_lead208_f2LO hc hr,
    NuclearPdf.isoscalarCorrectedRatio_f2LO, f2LO_nucleonAverage,
    NuclearPdf.IsospinDecomposition.f2LO_perNucleon_of_boundIsospinSymmetry h, charge_u, charge_d]
  simp only [pi_nucleonAverage_apply, nucleonAverage_eq_div, Nucleus.lead208_protonNumber,
    Nucleus.lead208_neutronNumber, Nucleus.lead208_massNumber]
  push_cast
  field_simp
  ring

end NuclearPdf.IsospinDecomposition

end lead208

end PDF
end Parton
end Particles
end EpsilonEridani
