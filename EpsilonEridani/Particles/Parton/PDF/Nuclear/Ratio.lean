/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Isospin
public import EpsilonEridani.QFT.Scattering.DIS.CrossSection

/-!
# The nuclear modification ratio and the structure-function ratio

A nuclear effect is quoted as a ratio to a free nucleon, and there are several such ratios. This
file defines them and proves the relations among them.

* The **modification ratio** `R_i^A(x, Q²) = f_i^A(x, Q²) / f_i^N(x, Q²)`
  (`NuclearPdf.modificationRatio`) is the per-nucleon nuclear density of flavour `i` over the
  density of a free-nucleon reference `f^N`, at the same momentum fraction and scale. The reference
  is an argument, not a default: the free proton `p`, the free neutron `n` and the isoscalar
  average `(p + n) / 2` (`isoscalarAverage`) give three different functions. The isoscalar one is
  the harmonic mean of the other two (`inv_modificationRatio_isoscalarAverage`).
* The **structure-function ratio** `R_{F₂}^A(x, Q²) = F₂^A(x / A, Q²) / (A F₂^N(x, Q²))`
  (`structureFunctionRatio`) is what an experiment reports. Here `F₂^A` is the structure function
  of the whole nucleus, a function of the momentum fraction `x_A = x / A` relative to the nuclear
  momentum, and `x` is the per-nucleon momentum fraction of `NuclearPdf`.
* The **isoscalar-corrected ratio** (`isoscalarCorrectedRatio`) is the structure-function ratio with
  the free-nucleon denominator replaced by the isospin content of the nucleus itself,
  `(Z F₂^p + N F₂^n) / A`.

They are different functions, and the theorems below relate them.

* At leading order, `F₂ = x ∑_i e_i² f_i` (`QFT.Scattering.DIS.f2LO`), the per-nucleus structure
  function is `A` times the per-nucleon one (`NuclearPdf.f2LO_perNucleus_div`), so the
  structure-function ratio is the ratio of the per-nucleon structure functions
  (`NuclearPdf.structureFunctionRatio_f2LO`). It is the average of the modification ratios
  weighted by `e_i² f_i^N` (`NuclearPdf.structureFunctionRatio_f2LO_eq_sum_div`); hence it equals
  a common value of the charged-flavour modification ratios
  (`NuclearPdf.structureFunctionRatio_f2LO_of_forall_modificationRatio_eq`), and lies below (above)
  `r` when they all do (`NuclearPdf.structureFunctionRatio_f2LO_le`,
  `NuclearPdf.structureFunctionRatio_f2LO_lt`, `NuclearPdf.le_structureFunctionRatio_f2LO`,
  `NuclearPdf.lt_structureFunctionRatio_f2LO`). None of this needs an isospin assumption.
* The isoscalar-corrected ratio and the ratio against the isoscalar average coincide exactly when
  the nucleus is isoscalar or the free proton and neutron structure functions agree at that point
  (`isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_iff`, which assumes only
  `F₂^A ≠ 0`); for lead-208 they differ wherever `F₂^A ≠ 0` and `F₂^p ≠ F₂^n`
  (`isoscalarCorrectedRatio_lead208_ne`). At leading order the structure function of the nucleon
  average is the nucleon average of the structure functions (`f2LO_nucleonAverage`), and a nucleus
  made of unmodified free nucleons has isoscalar-corrected ratio one
  (`NuclearPdf.isoscalarCorrectedRatio_f2LO_eq_one`): the isospin asymmetry of the nucleus is
  removed by construction.
* For an isoscalar nucleus under bound isospin symmetry, with free neutron densities the isospin
  rotation of the free proton's, the modification ratio against the isoscalar average is the same
  for a parton and its isospin partner, so `R_u^A = R_d^A`
  (`NuclearPdf.IsospinDecomposition.modificationRatio_isoscalarAverage_apply_eq`).

Beyond leading order the structure functions are convolutions of the densities, the gluon
included, with hard kernels, and the structure-function ratio is no longer an average of
modification ratios; that relation is not treated here.

## Main definitions

* `isoscalarAverage p n`: the isoscalar free-nucleon densities `(p + n) / 2`.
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

/-! ### The isoscalar average -/

/-- The *isoscalar average* `(p + n) / 2` of free-proton densities `p` and free-neutron
densities `n`: the per-nucleon densities of a free isoscalar nucleon pair. -/
def isoscalarAverage (p n : Pdf Flavor) : Pdf Flavor :=
  midpoint ℝ n p

lemma isoscalarAverage_def (p n : Pdf Flavor) : isoscalarAverage p n = midpoint ℝ n p :=
  (rfl)

@[simp]
lemma isoscalarAverage_apply (p n : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) :
    isoscalarAverage p n i x Q2 = (p i x Q2 + n i x Q2) / 2 := by
  simp only [isoscalarAverage_def, midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, invOf_eq_inv]
  ring

lemma isoscalarAverage_comm (p n : Pdf Flavor) : isoscalarAverage p n = isoscalarAverage n p :=
  midpoint_comm n p

@[simp]
lemma isoscalarAverage_self (p : Pdf Flavor) : isoscalarAverage p p = p :=
  midpoint_self ℝ p

/-- The nucleon average of an isoscalar nucleus is the isoscalar average. -/
lemma nucleonAverage_eq_isoscalarAverage {nuc : Nucleus} (h : nuc.IsIsoscalar)
    (p n : Pdf Flavor) : nucleonAverage nuc p n = isoscalarAverage p n := by
  funext i x Q2
  rw [nucleonAverage_apply_of_isIsoscalar h, isoscalarAverage_apply]

/-- Relabelling the partons commutes with taking the isoscalar average. -/
@[simp]
lemma comap_isoscalarAverage {κ : Type} (σ : κ → Flavor) (p n : Pdf Flavor) :
    comap σ (isoscalarAverage p n) = isoscalarAverage (comap σ p) (comap σ n) := by
  funext k x Q2
  simp only [comap_apply, isoscalarAverage_apply]

/-- If the free neutron is the isospin rotation `τ` of the free proton, for an involution `τ`,
the isoscalar average is invariant under `τ`. -/
lemma comap_isoscalarAverage_comap_self {τ : Flavor → Flavor} (hτ : Function.Involutive τ)
    (p : Pdf Flavor) :
    comap τ (isoscalarAverage p (comap τ p)) = isoscalarAverage p (comap τ p) := by
  funext i x Q2
  simp only [comap_apply, isoscalarAverage_apply, hτ i]
  ring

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
lemma modificationRatio_mul (h : fN i x Q2 ≠ 0) :
    f.modificationRatio fN i x Q2 * fN i x Q2 = f.perNucleon i x Q2 :=
  div_mul_cancel₀ _ h

/-- The ratio of the nuclear densities to themselves is one wherever they do not vanish; for a free
nucleon, `A = 1`, this is the statement that the free limit of the ratio is one. -/
lemma modificationRatio_perNucleon (h : f.perNucleon i x Q2 ≠ 0) :
    f.modificationRatio f.perNucleon i x Q2 = 1 :=
  div_self h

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

/-- **The isoscalar ratio is the harmonic mean of the proton and neutron ratios**:
`1 / R^{(p+n)/2} = (1 / R^p + 1 / R^n) / 2`. -/
theorem inv_modificationRatio_isoscalarAverage (p n : Pdf Flavor) :
    (f.modificationRatio (isoscalarAverage p n) i x Q2)⁻¹ =
      ((f.modificationRatio p i x Q2)⁻¹ + (f.modificationRatio n i x Q2)⁻¹) / 2 := by
  simp only [modificationRatio_def, inv_div, isoscalarAverage_apply]
  ring

namespace IsospinDecomposition

variable {f} {d : f.IsospinDecomposition} {τ : Flavor → Flavor}

/-- **For an isoscalar nucleus the isoscalar ratio is isospin-symmetric.** Under bound isospin
symmetry for an involution `τ`, an isoscalar nucleus, measured against the isoscalar average of free
nucleons related by the same rotation, has the same modification ratio for a parton and its isospin
partner; with `τ` the exchange of up and down, `R_u^A = R_d^A`. -/
theorem modificationRatio_isoscalarAverage_apply_eq (h : d.BoundIsospinSymmetry τ)
    (hτ : Function.Involutive τ) (hnuc : nuc.IsIsoscalar) (p : Pdf Flavor) (i : Flavor)
    (x Q2 : ℝ) :
    f.modificationRatio (isoscalarAverage p (comap τ p)) (τ i) x Q2 =
      f.modificationRatio (isoscalarAverage p (comap τ p)) i x Q2 := by
  have hp := congrFun (congrFun (congrFun (comap_isoscalarAverage_comap_self hτ p) i) x) Q2
  rw [comap_apply] at hp
  rw [modificationRatio_def, modificationRatio_def, hp,
    perNucleon_apply_eq_of_isIsoscalar h hτ hnuc]

end IsospinDecomposition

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

/-! ### The isoscalar-corrected ratio -/

/-- The *isoscalar-corrected ratio*: the structure-function ratio with the free-nucleon reference
replaced by the isospin content of the nucleus itself, `(Z F₂^p + N F₂^n) / A`, so that it equals
`F₂^A(x / A, Q²) / (Z F₂^p(x, Q²) + N F₂^n(x, Q²))` (`isoscalarCorrectedRatio_eq_div`). -/
def isoscalarCorrectedRatio (nuc : Nucleus) (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) : ℝ :=
  structureFunctionRatio nuc F2A
    (fun x Q2 => (nuc.protonNumber * F2p x Q2 + nuc.neutronNumber * F2n x Q2) / nuc.massNumber)
    x Q2

lemma isoscalarCorrectedRatio_def (nuc : Nucleus) (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 = structureFunctionRatio nuc F2A
      (fun x Q2 => (nuc.protonNumber * F2p x Q2 + nuc.neutronNumber * F2n x Q2) / nuc.massNumber)
      x Q2 :=
  (rfl)

lemma isoscalarCorrectedRatio_eq_div (nuc : Nucleus) (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 =
      F2A (x / nuc.massNumber) Q2 /
        (nuc.protonNumber * F2p x Q2 + nuc.neutronNumber * F2n x Q2) := by
  rw [isoscalarCorrectedRatio_def, structureFunctionRatio_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 nuc.massNumber_ne_zero)]

/-- For an isoscalar nucleus the isoscalar-corrected ratio is the ratio against the isoscalar
average of the free nucleons. -/
lemma isoscalarCorrectedRatio_of_isIsoscalar {nuc : Nucleus} (h : nuc.IsIsoscalar)
    (F2A F2p F2n : ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 =
      structureFunctionRatio nuc F2A (fun x Q2 => (F2p x Q2 + F2n x Q2) / 2) x Q2 := by
  have hZ : (nuc.massNumber : ℝ) = 2 * nuc.protonNumber := by
    exact_mod_cast (nuc.isIsoscalar_def.1 h).symm
  have hZ0 : (nuc.protonNumber : ℝ) ≠ 0 := by
    intro h0
    simp [h0] at hZ
  rw [isoscalarCorrectedRatio_def,
    ← (nuc.isIsoscalar_iff_cast_protonNumber_eq_cast_neutronNumber).1 h, hZ]
  congr 2
  funext x Q2
  field_simp

/-- **When the isoscalar correction does nothing.** Where the nuclear structure function does not
vanish, the isoscalar-corrected ratio equals the ratio against the isoscalar average exactly when
the nucleus is isoscalar or the free proton and neutron structure functions agree at that point. -/
theorem isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_iff {nuc : Nucleus}
    {F2A F2p F2n : ℝ → ℝ → ℝ} {x Q2 : ℝ} (hA : F2A (x / nuc.massNumber) Q2 ≠ 0) :
    isoscalarCorrectedRatio nuc F2A F2p F2n x Q2 =
        structureFunctionRatio nuc F2A (fun x Q2 => (F2p x Q2 + F2n x Q2) / 2) x Q2 ↔
      nuc.IsIsoscalar ∨ F2p x Q2 = F2n x Q2 := by
  have hAZN : (nuc.massNumber : ℝ) = nuc.protonNumber + nuc.neutronNumber := by
    exact_mod_cast nuc.protonNumber_add_neutronNumber.symm
  rw [isoscalarCorrectedRatio_eq_div, structureFunctionRatio_def,
    div_eq_mul_inv (F2A (x / nuc.massNumber) Q2), div_eq_mul_inv (F2A (x / nuc.massNumber) Q2),
    mul_right_inj' hA, inv_inj, hAZN, ← sub_eq_zero,
    nuc.isIsoscalar_iff_cast_protonNumber_eq_cast_neutronNumber (α := ℝ)]
  -- `Z p + N n - (Z + N) (p + n) / 2 = (Z - N) (p - n) / 2`.
  rw [show (nuc.protonNumber * F2p x Q2 + nuc.neutronNumber * F2n x Q2 : ℝ) -
      (nuc.protonNumber + nuc.neutronNumber) * ((F2p x Q2 + F2n x Q2) / 2) =
      (nuc.protonNumber - nuc.neutronNumber) * (F2p x Q2 - F2n x Q2) / 2 by ring]
  simp only [div_eq_zero_iff, two_ne_zero, or_false, mul_eq_zero, sub_eq_zero]

/-- For lead-208 the isoscalar-corrected ratio differs from the ratio against the isoscalar average
wherever the nuclear structure function does not vanish and the free proton and neutron structure
functions differ. -/
theorem isoscalarCorrectedRatio_lead208_ne {F2A F2p F2n : ℝ → ℝ → ℝ} {x Q2 : ℝ}
    (hA : F2A (x / 208) Q2 ≠ 0) (hne : F2p x Q2 ≠ F2n x Q2) :
    isoscalarCorrectedRatio Nucleus.lead208 F2A F2p F2n x Q2 ≠
      structureFunctionRatio Nucleus.lead208 F2A (fun x Q2 => (F2p x Q2 + F2n x Q2) / 2) x Q2 := by
  rw [Ne, isoscalarCorrectedRatio_eq_structureFunctionRatio_isoscalarAverage_iff
    (by simpa using hA)]
  exact not_or.2 ⟨Nucleus.not_isIsoscalar_lead208, hne⟩

/-! ### Leading order -/

section f2LO

variable [Fintype Flavor] (e : Flavor → ℝ) {nuc : Nucleus}

/-- At leading order the structure function of the nucleon average is the nucleon average of the
structure functions, `F₂[(Z p + N n) / A] = (Z F₂[p] + N F₂[n]) / A`. -/
lemma f2LO_nucleonAverage (p n : Pdf Flavor) (x Q2 : ℝ) :
    f2LO e (nucleonAverage nuc p n) x Q2 =
      (nuc.protonNumber * f2LO e p x Q2 + nuc.neutronNumber * f2LO e n x Q2) / nuc.massNumber := by
  simp only [f2LO_def, nucleonAverage_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end f2LO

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
average of the modification ratios `R_i^A` weighted by `e_i² f_i^N`. -/
theorem structureFunctionRatio_f2LO_eq_sum_div (hx : x ≠ 0) (hN : ∀ i, e i ≠ 0 → fN i x Q2 ≠ 0) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 =
      (∑ i, e i ^ 2 * fN i x Q2 * f.modificationRatio fN i x Q2) / ∑ i, e i ^ 2 * fN i x Q2 := by
  rw [structureFunctionRatio_f2LO, f2LO_def, f2LO_def, mul_div_mul_left _ _ hx]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : e i = 0
  · simp [he]
  · rw [mul_assoc, mul_comm (fN i x Q2), modificationRatio_mul (hN i he)]

/-- At leading order, if every charged flavour has the same modification ratio `r`, so does the
structure function. -/
theorem structureFunctionRatio_f2LO_of_forall_modificationRatio_eq {r : ℝ} (hx : x ≠ 0)
    (hN : ∀ i, e i ≠ 0 → fN i x Q2 ≠ 0) (hsum : ∑ i, e i ^ 2 * fN i x Q2 ≠ 0)
    (hr : ∀ i, e i ≠ 0 → f.modificationRatio fN i x Q2 = r) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 = r := by
  rw [structureFunctionRatio_f2LO_eq_sum_div hx hN, div_eq_iff hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : e i = 0
  · simp [he]
  · rw [hr i he]
    ring

/-- The structure-function ratio minus `r` is the charge-weighted average of the modification
ratios minus `r`. -/
private lemma structureFunctionRatio_f2LO_sub_eq (hx : x ≠ 0) (hN : ∀ i, e i ≠ 0 → fN i x Q2 ≠ 0)
    (hsum : ∑ i, e i ^ 2 * fN i x Q2 ≠ 0) (r : ℝ) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 - r =
      (∑ i, e i ^ 2 * fN i x Q2 * (f.modificationRatio fN i x Q2 - r)) /
        ∑ i, e i ^ 2 * fN i x Q2 := by
  rw [structureFunctionRatio_f2LO_eq_sum_div hx hN, eq_div_iff hsum, sub_mul,
    div_mul_cancel₀ _ hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- With positive reference densities on the charged flavours, at least one of which exists, the
sum of the weights `e_i² f_i^N` is positive. -/
private lemma sum_sq_mul_pos (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2) (he : ∃ i, e i ≠ 0) :
    0 < ∑ i, e i ^ 2 * fN i x Q2 := by
  obtain ⟨j, hj⟩ := he
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, mul_pos (by positivity) (hN j hj)⟩
  by_cases hi : e i = 0
  · simp [hi]
  · exact mul_nonneg (sq_nonneg _) (hN i hi).le

/-- **Suppression in every charged flavour is suppression of the structure function.** At leading
order, with positive reference densities on the charged flavours, at least one of which exists, if
every charged-flavour modification ratio is at most `r`, so is the structure-function ratio. -/
theorem structureFunctionRatio_f2LO_le {r : ℝ} (hx : x ≠ 0) (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → f.modificationRatio fN i x Q2 ≤ r) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 ≤ r := by
  have hpos := sum_sq_mul_pos hN he
  rw [← sub_nonpos, structureFunctionRatio_f2LO_sub_eq hx (fun i hi => (hN i hi).ne') hpos.ne' r]
  refine div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun i _ => ?_) hpos.le
  by_cases hi : e i = 0
  · simp [hi]
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (hN i hi).le)
      (sub_nonpos.2 (hr i hi))

/-- At leading order, with positive reference densities on the charged flavours, at least one of
which exists, if every charged-flavour modification ratio is at least `r`, so is the
structure-function ratio. -/
theorem le_structureFunctionRatio_f2LO {r : ℝ} (hx : x ≠ 0) (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → r ≤ f.modificationRatio fN i x Q2) :
    r ≤ structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 := by
  have hpos := sum_sq_mul_pos hN he
  rw [← sub_nonneg, structureFunctionRatio_f2LO_sub_eq hx (fun i hi => (hN i hi).ne') hpos.ne' r]
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hpos.le
  by_cases hi : e i = 0
  · simp [hi]
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (hN i hi).le) (sub_nonneg.2 (hr i hi))

/-- At leading order, with positive reference densities on the charged flavours, at least one of
which exists, if every charged-flavour modification ratio is below `r`, so is the
structure-function ratio. -/
theorem structureFunctionRatio_f2LO_lt {r : ℝ} (hx : x ≠ 0) (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → f.modificationRatio fN i x Q2 < r) :
    structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 < r := by
  have hpos := sum_sq_mul_pos hN he
  obtain ⟨j, hj⟩ := he
  rw [← sub_neg, structureFunctionRatio_f2LO_sub_eq hx (fun i hi => (hN i hi).ne') hpos.ne' r]
  refine div_neg_of_neg_of_pos (Finset.sum_neg' (fun i _ => ?_)
    ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg (mul_pos (by positivity) (hN j hj))
      (sub_neg.2 (hr j hj))⟩) hpos
  by_cases hi : e i = 0
  · simp [hi]
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (hN i hi).le)
      (sub_nonpos.2 (hr i hi).le)

/-- At leading order, with positive reference densities on the charged flavours, at least one of
which exists, if every charged-flavour modification ratio is above `r`, so is the
structure-function ratio. -/
theorem lt_structureFunctionRatio_f2LO {r : ℝ} (hx : x ≠ 0) (hN : ∀ i, e i ≠ 0 → 0 < fN i x Q2)
    (he : ∃ i, e i ≠ 0) (hr : ∀ i, e i ≠ 0 → r < f.modificationRatio fN i x Q2) :
    r < structureFunctionRatio nuc (f2LO e f.perNucleus) (f2LO e fN) x Q2 := by
  have hpos := sum_sq_mul_pos hN he
  obtain ⟨j, hj⟩ := he
  rw [← sub_pos, structureFunctionRatio_f2LO_sub_eq hx (fun i hi => (hN i hi).ne') hpos.ne' r]
  refine div_pos (Finset.sum_pos' (fun i _ => ?_)
    ⟨j, Finset.mem_univ _, mul_pos (mul_pos (by positivity) (hN j hj)) (sub_pos.2 (hr j hj))⟩)
    hpos
  by_cases hi : e i = 0
  · simp [hi]
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (hN i hi).le) (sub_nonneg.2 (hr i hi).le)

variable (f e)

/-- At leading order the isoscalar-corrected ratio is the ratio of the per-nucleon structure
function of the nucleus to that of the nucleon average of the free proton and neutron. -/
theorem isoscalarCorrectedRatio_f2LO (p n : Pdf Flavor) (x Q2 : ℝ) :
    isoscalarCorrectedRatio nuc (f2LO e f.perNucleus) (f2LO e p) (f2LO e n) x Q2 =
      f2LO e f.perNucleon x Q2 / f2LO e (nucleonAverage nuc p n) x Q2 := by
  rw [isoscalarCorrectedRatio_def]
  simp_rw [← f2LO_nucleonAverage e p n]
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

end NuclearPdf

end PDF
end Parton
end Particles
end EpsilonEridani
