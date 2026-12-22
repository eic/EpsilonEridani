/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Positivity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
/-!

# An explicit collinear PDF model

## i. Overview

`EpsilonEridani.Particles.Parton.PDF.Assumptions` had no instance anywhere in the repository: every
result stated against it was conditional, and a hypothesis bundle with no model is not known
to be satisfiable at all. This module supplies one. `modelPdf Flavor a b` is the valence-like
shape `x^a (1-x)^b` on `[0, 1]`, zero outside, independent of flavour and of scale.

Both halves of the bundle are discharged for it. The physical half
(`isPartonDensity_modelPdf`) holds because the shape is nonnegative on `[0, 1]` and the
support is imposed by construction. The analytic half (`regularity_modelPdf`) —
measurability in the momentum fraction and integrability of every Mellin-moment integrand —
holds because the shape is continuous and the support is compact. The analytic half is the
part that was a genuine obligation; the physical half is what "parton density" means.

The same shape carried by a diagonal spin-density matrix discharges
`EpsilonEridani.Particles.Parton.PDF.SpinDensityAssumptions`
(`spinDensityAssumptions_modelSpinDensity`), which likewise had no instance.

Every Mellin moment of the model is available in closed form: the shape integrates to the Euler
Beta value `a! b! / (a + b + 1)!` (`integral_betaShape`), so the `n`-th moment is
`(n + a)! b! / (n + a + b + 1)!` (`mellinMoment_modelPdf`). Any density whose partons all carry
scale-independent number densities, rescaled parton by parton (`PDF.weight`) with weights `w` that
put unit total momentum on it at every scale, carries the sum-rule bundle
(`PDF.sumRuleAssumptionsWeight`, in `EpsilonEridani.Particles.Parton.PDF.Basic`): a model with
prescribed valence targets. The shape `1 - x`, whose moments are `1 / ((n + 1) (n + 2))`, is one
such density at weights summing to six, each unit of weight carrying the momentum fraction `1 / 6`
(`sumRuleAssumptionsWeightModelPdfZeroOne`). So is the model `momentMatchedExponentTwoModelPdf ι`,
the shape `(2/3) (1 - x)^2 (1 + 5 x)` on every parton
(`momentMatchedExponentTwoModelPdf_apply_of_mem_Icc`), whose number and momentum moments are
matched to those of `1 - x` (`mellinMoment_zero_momentMatchedExponentTwoModelPdf`,
`mellinMoment_one_momentMatchedExponentTwoModelPdf`) although it vanishes quadratically at `x = 1`.

## ii. Key results

- `EpsilonEridani.Particles.Parton.PDF.comap_modelPdf`
- `EpsilonEridani.Particles.Parton.PDF.assumptions_modelPdf`
- `EpsilonEridani.Particles.Parton.PDF.regularity_modelPdf`
- `EpsilonEridani.Particles.Parton.PDF.isPartonDensity_modelPdf`
- `EpsilonEridani.Particles.Parton.PDF.mellinMoment_modelPdf`
- `EpsilonEridani.Particles.Parton.PDF.mellinMoment_momentMatchedExponentTwoModelPdf`
- `EpsilonEridani.Particles.Parton.PDF.sumRuleAssumptionsWeightModelPdfZeroOne`
- `EpsilonEridani.Particles.Parton.PDF.spinDensityAssumptions_modelSpinDensity`

## iii. Table of contents

- A. The shape and the model
- B. The physical half
- C. The analytic half
- D. Moments in closed form
- E. A moment-matched model of exponent two
- F. The spin-density model

## Implementation notes

The exponents are natural numbers, not reals. A realistic small-`x` fit wants `x^a` with
`-1 < a < 0`, which is `Real.rpow` and needs the Beta-integral convergence argument in place
of continuity on a compact set; that generalization is not attempted here. The statements about
the model are uniform in `a` and `b`, except for two specializations of the closed-form moment
with the factorials evaluated, the form in which `simp` evaluates moments:
`mellinMoment_modelPdf_zero_one` for the shape `1 - x` (`a = 0`, `b = 1`), on which the meson
valence model is built, and `mellinMoment_modelPdf_zero_two` for the shape `(1 - x)^2` (`a = 0`,
`b = 2`). The sum-rule bundle of a rescaled density is stated generally in
`EpsilonEridani.Particles.Parton.PDF.Basic`, for any density whose partons carry scale-independent
number densities, rescaled by weights `w` that put unit total momentum on it
(`sum_mellinMoment_one_weight`, `sumRuleAssumptionsWeight`);
`sum_mellinMoment_one_weight_modelPdf_zero_one` and `sumRuleAssumptionsWeightModelPdfZeroOne` are
its instances for the shape `1 - x`, of moments `1 / 2` and `1 / 6`, at weights summing to six.

-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

variable {Flavor : Type}

/-! ### A. The shape and the model -/

/-- The valence-like shape `x^a (1-x)^b`, before restriction to the physical support. -/
def betaShape (a b : ℕ) (x : ℝ) : ℝ := x ^ a * (1 - x) ^ b

/-- The shape is continuous, being a polynomial. -/
lemma continuous_betaShape (a b : ℕ) : Continuous (betaShape a b) :=
  (continuous_pow a).mul ((continuous_const.sub continuous_id).pow b)

/-- The shape is nonnegative on the physical interval. -/
lemma betaShape_nonneg {a b : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ betaShape a b x :=
  mul_nonneg (pow_nonneg hx0 a) (pow_nonneg (by linarith) b)

/-- The explicit collinear PDF: `x^a (1-x)^b` on `[0, 1]` and `0` outside, at every flavour
and every scale. -/
def modelPdf (Flavor : Type) (a b : ℕ) : Pdf Flavor :=
  fun _ x _ => Set.indicator (Set.Icc (0 : ℝ) 1) (betaShape a b) x

/-- Unfolding lemma for the model. -/
lemma modelPdf_apply (Flavor : Type) (a b : ℕ) (i : Flavor) (x Q2 : ℝ) :
    modelPdf Flavor a b i x Q2 = Set.indicator (Set.Icc (0 : ℝ) 1) (betaShape a b) x := rfl

/-- **The model in closed form on the unit interval**: there every parton carries
`x^a (1 - x)^b`. -/
lemma modelPdf_apply_of_mem_Icc (Flavor : Type) (a b : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (i : Flavor) (Q2 : ℝ) : modelPdf Flavor a b i x Q2 = x ^ a * (1 - x) ^ b := by
  rw [modelPdf_apply, Set.indicator_of_mem hx, betaShape]

/-- The flat model `a = b = 0` is `1` on the unit interval. -/
lemma modelPdf_zero_zero_apply_of_mem_Icc (Flavor : Type) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (i : Flavor) (Q2 : ℝ) : modelPdf Flavor 0 0 i x Q2 = 1 := by
  rw [modelPdf_apply_of_mem_Icc Flavor 0 0 hx, pow_zero, pow_zero, mul_one]

/-- The model does not depend on the parton index, so reindexing it gives the model over the new
index type. -/
@[simp]
lemma comap_modelPdf {ι κ : Type} (σ : κ → ι) (a b : ℕ) :
    comap σ (modelPdf ι a b) = modelPdf κ a b := rfl

/-! ### B. The physical half -/

/-- The model vanishes off the physical interval, by construction. -/
lemma modelPdf_eq_zero_of_notMem (Flavor : Type) {a b : ℕ} {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) (i : Flavor) (Q2 : ℝ) :
    modelPdf Flavor a b i x Q2 = 0 := by
  rw [modelPdf_apply]
  simp [hx]

/-- **The model is a parton density**: supported in `[0, 1]`, and nonnegative there. -/
lemma isPartonDensity_modelPdf (Flavor : Type) (a b : ℕ) :
    IsPartonDensity (modelPdf Flavor a b) := by
  refine ⟨?_, ?_⟩
  · intro i x Q2 hx
    refine modelPdf_eq_zero_of_notMem Flavor ?_ i Q2
    rcases hx with h | h
    · exact fun hm => absurd hm.1 (not_le.mpr h)
    · exact fun hm => absurd hm.2 (not_le.mpr h)
  · intro i x Q2 hx0 hx1
    have h : Set.indicator (Set.Icc (0 : ℝ) 1) (betaShape a b) x = betaShape a b x := by
      simp [Set.mem_Icc, hx0, hx1]
    rw [modelPdf_apply, h]
    exact betaShape_nonneg hx0 hx1

/-! ### C. The analytic half -/

/-- Every Mellin-moment integrand of the model is integrable: it is the indicator of a
compact interval carrying a continuous function. -/
lemma modelPdf_momentIntegrable (Flavor : Type) (a b n : ℕ) (i : Flavor) (Q2 : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ n * modelPdf Flavor a b i x Q2) := by
  have hrw : (fun x : ℝ => x ^ n * modelPdf Flavor a b i x Q2)
      = Set.indicator (Set.Icc (0 : ℝ) 1) (fun y : ℝ => y ^ n * betaShape a b y) := by
    funext x
    rw [modelPdf_apply]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [hx]
    · simp [hx]
  rw [hrw]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    ((continuous_pow n).mul (continuous_betaShape a b)).integrableOn_Icc

/-- **The analytic half of `Assumptions` holds for the model**: measurability in the momentum
fraction, and integrability of every Mellin-moment integrand. This is the half that was a
real obligation. -/
lemma regularity_modelPdf (Flavor : Type) (a b : ℕ) : Regularity (modelPdf Flavor a b) := by
  refine ⟨?_, ?_⟩
  · intro i Q2
    exact ((continuous_betaShape a b).measurable.indicator
      measurableSet_Icc).aestronglyMeasurable
  · intro n i Q2
    exact modelPdf_momentIntegrable Flavor a b n i Q2

/-- **`PDF.Assumptions` is satisfiable, by an explicit model.** -/
lemma assumptions_modelPdf (Flavor : Type) (a b : ℕ) : Assumptions (modelPdf Flavor a b) :=
  assumptions_iff.mpr ⟨isPartonDensity_modelPdf Flavor a b, regularity_modelPdf Flavor a b⟩

/-- Every Mellin moment of the model is nonnegative. -/
lemma mellinMoment_modelPdf_nonneg (Flavor : Type) (a b n : ℕ) (i : Flavor) (Q2 : ℝ) :
    0 ≤ mellinMoment (modelPdf Flavor a b) n i Q2 := by
  refine MeasureTheory.setIntegral_nonneg measurableSet_Icc ?_
  intro x hx
  exact mul_nonneg (pow_nonneg hx.1 n)
    ((isPartonDensity_modelPdf Flavor a b).nonneg i x Q2 hx.1 hx.2)

/-! ### D. Moments in closed form -/

/-- **The Euler Beta value of the shape**: `∫₀¹ x^a (1 - x)^b dx = a! b! / (a + b + 1)!`. This is
Euler's beta integral `TauCeti.integral_rpow_mul_one_sub_rpow` at the parameters `a + 1` and
`b + 1`, with `Β(a + 1, b + 1) = Γ(a + 1) Γ(b + 1) / Γ(a + b + 2)` evaluated by factorials. -/
lemma integral_betaShape (a b : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1, betaShape a b x = (a ! * b ! : ℝ) / (a + b + 1)! := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := (a : ℝ) + 1) (b := (b : ℝ) + 1)
    (by positivity) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [betaShape]
  rw [h, ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show (a : ℝ) + 1 + (b + 1) = ((a + b + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial]

/-- **The Mellin moments of the model in closed form**: `∫₀¹ xⁿ x^a (1 - x)^b dx` is the Euler
Beta value `(n + a)! b! / (n + a + b + 1)!`, at every flavour and every scale. -/
lemma mellinMoment_modelPdf (Flavor : Type) (a b n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinMoment (modelPdf Flavor a b) n i Q2 = ((n + a)! * b ! : ℝ) / (n + a + b + 1)! := by
  have key : mellinMoment (modelPdf Flavor a b) n i Q2
      = ∫ x in Set.Icc (0 : ℝ) 1, betaShape (n + a) b x :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => by
      rw [modelPdf_apply, Set.indicator_of_mem hx, betaShape, betaShape, pow_add]
      ring
  rw [key, integral_betaShape]

/-- **The Mellin moments of the model with exponents `a = 0` and `b = 1`**, the shape `1 - x`:
`∫₀¹ xⁿ (1 - x) dx = 1 / ((n + 1) (n + 2))`. In particular the model carries number density
`1 / 2`, `n = 0`, and momentum fraction `1 / 6`, `n = 1`, at each of its flavours. This is the
`a = 0`, `b = 1` case of `mellinMoment_modelPdf` with the factorials evaluated. -/
@[simp]
lemma mellinMoment_modelPdf_zero_one (Flavor : Type) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinMoment (modelPdf Flavor 0 1) n i Q2 = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [mellinMoment_modelPdf, Nat.add_zero, Nat.factorial_one,
    Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- **The Mellin moments of the model with exponents `a = 0` and `b = 2`**, the shape
`(1 - x)^2`: `∫₀¹ xⁿ (1 - x)^2 dx = 2 / ((n + 1) (n + 2) (n + 3))`. This is the `a = 0`, `b = 2`
case of `mellinMoment_modelPdf` with the factorials evaluated. -/
@[simp]
lemma mellinMoment_modelPdf_zero_two (Flavor : Type) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinMoment (modelPdf Flavor 0 2) n i Q2 =
      2 * (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))⁻¹ := by
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [mellinMoment_modelPdf, Nat.add_zero, Nat.factorial_two,
    Nat.factorial_succ (n + 2), Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  field_simp
  ring

/-- **Raising the power of `x` in the model shifts its moments**: the moment `n` of the shape
`x^(a + 1) (1 - x)^b` is the moment `n + 1` of `x^a (1 - x)^b`. -/
lemma mellinMoment_modelPdf_succ_left (Flavor : Type) (a b n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinMoment (modelPdf Flavor (a + 1) b) n i Q2 =
      mellinMoment (modelPdf Flavor a b) (n + 1) i Q2 := by
  rw [mellinMoment_modelPdf, mellinMoment_modelPdf, show n + (a + 1) = n + 1 + a by omega]

/-- **The weighted momentum fractions of the shape `1 - x` sum to one** under weights summing to
six: each flavour of the model with exponents `a = 0` and `b = 1` carries the momentum fraction
`1 / 6`. -/
lemma sum_mul_mellinMoment_one_modelPdf_zero_one [Fintype Flavor] {w : Flavor → ℝ}
    (hw : ∑ i, w i = 6) (Q2 : ℝ) :
    ∑ i, w i * mellinMoment (modelPdf Flavor 0 1) 1 i Q2 = 1 := by
  simp only [mellinMoment_modelPdf_zero_one, ← Finset.sum_mul, hw]
  norm_num

/-- **The momentum sum rule for a rescaled shape `1 - x`.** Rescaling the model with exponents
`a = 0` and `b = 1` by weights summing to six puts unit total momentum on the density, each unit
of weight carrying the momentum fraction `1 / 6`. -/
lemma sum_mellinMoment_one_weight_modelPdf_zero_one [Fintype Flavor] {w : Flavor → ℝ}
    (hw : ∑ i, w i = 6) (Q2 : ℝ) :
    ∑ i, mellinMoment (weight w (modelPdf Flavor 0 1)) 1 i Q2 = 1 :=
  sum_mellinMoment_one_weight (sum_mul_mellinMoment_one_modelPdf_zero_one hw Q2)

/-- **The sum-rule bundle of a rescaled shape `1 - x`**: the model with exponents `a = 0` and
`b = 1`, rescaled by weights summing to six, carries the sum-rule bundle `SumRuleAssumptions`,
the valence target of each flavour being half its weight. -/
def sumRuleAssumptionsWeightModelPdfZeroOne [Fintype Flavor] {w : Flavor → ℝ}
    (hw : ∑ i, w i = 6) :
    SumRuleAssumptions (weight w (modelPdf Flavor 0 1)) :=
  sumRuleAssumptionsWeight (m₀ := fun _ => 1 / 2) (fun _ _ => by norm_num)
    (sum_mul_mellinMoment_one_modelPdf_zero_one hw)

@[simp]
lemma sumRuleAssumptionsWeightModelPdfZeroOne_valenceTarget [Fintype Flavor] {w : Flavor → ℝ}
    (hw : ∑ i, w i = 6) (i : Flavor) :
    (sumRuleAssumptionsWeightModelPdfZeroOne hw).valenceTarget i = w i / 2 := by
  rw [sumRuleAssumptionsWeightModelPdfZeroOne, sumRuleAssumptionsWeight_valenceTarget]
  ring

/-! ### E. A moment-matched model of exponent two -/

section ExponentTwoModel

variable (ι : Type)

/-- **A model density of large-`x` exponent two with the number and momentum moments of `1 - x`**:
every parton carries the shape `(2/3) (1 - x)^2 + (10/3) x (1 - x)^2 = (2/3) (1 - x)^2 (1 + 5 x)`
on the unit interval. Its moments `n = 0` and `n = 1` are matched to the moments `1/2` and `1/6`
of the shape `1 - x` of `modelPdf ι 0 1` (`mellinMoment_momentMatchedExponentTwoModelPdf`), but
it vanishes quadratically at `x = 1` (`hasLargeXExponent_momentMatchedExponentTwoModelPdf`). The
model `modelPdf ι 0 2` of the shape `(1 - x)^2` also has exponent two, but number density `1/3`. -/
def momentMatchedExponentTwoModelPdf : Pdf ι :=
  weight (fun _ => 2 / 3) (modelPdf ι 0 2) + weight (fun _ => 10 / 3) (modelPdf ι 1 2)

/-- The moment-matched model of exponent two does not depend on the parton index, so reindexing it
gives the model over the new index type. -/
@[simp]
lemma comap_momentMatchedExponentTwoModelPdf {κ : Type} (σ : κ → ι) :
    comap σ (momentMatchedExponentTwoModelPdf ι) = momentMatchedExponentTwoModelPdf κ :=
  (rfl)

@[simp]
lemma momentMatchedExponentTwoModelPdf_apply (i : ι) (x Q2 : ℝ) :
    momentMatchedExponentTwoModelPdf ι i x Q2 =
      2 / 3 * modelPdf ι 0 2 i x Q2 + 10 / 3 * modelPdf ι 1 2 i x Q2 :=
  (rfl)

/-- **The moment-matched model of exponent two in closed form**: on the unit interval every parton
carries `(2/3) (1 - x)^2 (1 + 5 x)`. -/
lemma momentMatchedExponentTwoModelPdf_apply_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (i : ι) (Q2 : ℝ) :
    momentMatchedExponentTwoModelPdf ι i x Q2 = 2 / 3 * (1 - x) ^ 2 * (1 + 5 * x) := by
  rw [momentMatchedExponentTwoModelPdf_apply, modelPdf_apply_of_mem_Icc _ _ _ hx,
    modelPdf_apply_of_mem_Icc _ _ _ hx]
  ring

/-- The moment-matched model of exponent two satisfies the density assumptions: it is a sum of
positive multiples of model densities. -/
lemma assumptions_momentMatchedExponentTwoModelPdf :
    Assumptions (momentMatchedExponentTwoModelPdf ι) :=
  ((assumptions_modelPdf _ 0 2).weight fun _ => by norm_num).add
    ((assumptions_modelPdf _ 1 2).weight fun _ => by norm_num)

/-- **The Mellin moments of the moment-matched model of exponent two**: `4 (2 n + 3) / ((n + 1)
(n + 2) (n + 3) (n + 4))`, in particular `1/2` at `n = 0` and `1/6` at `n = 1`, the moments of
`1 - x`. -/
@[simp]
lemma mellinMoment_momentMatchedExponentTwoModelPdf (n : ℕ) (i : ι) (Q2 : ℝ) :
    mellinMoment (momentMatchedExponentTwoModelPdf ι) n i Q2 = 4 * (2 * (n : ℝ) + 3) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
  rw [momentMatchedExponentTwoModelPdf, mellinMoment_add
    (((regularity_modelPdf _ 0 2).weight _).momentIntegrable n i Q2).intervalIntegrable
    (((regularity_modelPdf _ 1 2).weight _).momentIntegrable n i Q2).intervalIntegrable,
    mellinMoment_weight, mellinMoment_weight, mellinMoment_modelPdf_succ_left,
    mellinMoment_modelPdf_zero_two, mellinMoment_modelPdf_zero_two]
  push_cast
  field_simp
  ring

/-- **The moment-matched model of exponent two has number density `1/2`**, that of the shape
`1 - x`, at every parton and every scale. -/
lemma mellinMoment_zero_momentMatchedExponentTwoModelPdf (i : ι) (Q2 : ℝ) :
    mellinMoment (momentMatchedExponentTwoModelPdf ι) 0 i Q2 = 1 / 2 := by
  rw [mellinMoment_momentMatchedExponentTwoModelPdf]
  norm_num

/-- **The moment-matched model of exponent two has momentum fraction `1/6`**, that of the shape
`1 - x`, at every parton and every scale. -/
lemma mellinMoment_one_momentMatchedExponentTwoModelPdf (i : ι) (Q2 : ℝ) :
    mellinMoment (momentMatchedExponentTwoModelPdf ι) 1 i Q2 = 1 / 6 := by
  rw [mellinMoment_momentMatchedExponentTwoModelPdf]
  norm_num

end ExponentTwoModel

/-! ### F. The spin-density model -/

/-- A diagonal spin-density family whose induced unpolarized density is `modelPdf`: all four
helicity-diagonal number densities equal `x^a (1-x)^b / 2` on `[0, 1]`. Positive
semidefiniteness of a diagonal matrix is nonnegativity of its entries. -/
def modelSpinDensity (Flavor : Type) (a b : ℕ) : Flavor → ℝ → ℝ → SpinDensity :=
  fun _ x _ =>
    { mat := Matrix.diagonal fun _ =>
        Set.indicator (Set.Icc (0 : ℝ) 1) (betaShape a b) x / 2
      posSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro j
        have h : 0 ≤ Set.indicator (Set.Icc (0 : ℝ) 1) (betaShape a b) x := by
          by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
          · have h1 : Set.indicator (Set.Icc (0 : ℝ) 1) (betaShape a b) x
                = betaShape a b x := by
              simp [hx]
            rw [h1]
            exact betaShape_nonneg hx.1 hx.2
          · simp [hx]
        linarith }

/-- The unpolarized density induced by the diagonal model is `modelPdf`. -/
lemma f1_modelSpinDensity (Flavor : Type) (a b : ℕ) (i : Flavor) (x Q2 : ℝ) :
    f1 (modelSpinDensity Flavor a b i x Q2) = modelPdf Flavor a b i x Q2 := by
  have hdiag : ∀ j : Fin 4, (modelSpinDensity Flavor a b i x Q2).mat j j
      = Set.indicator (Set.Icc (0 : ℝ) 1) (betaShape a b) x / 2 := by
    intro j
    exact Matrix.diagonal_apply_eq _ j
  rw [f1_def, hdiag idxPP, hdiag idxPM, hdiag idxMP, hdiag idxMM, modelPdf_apply]
  ring

/-- **`SpinDensityAssumptions` is satisfiable, by an explicit model.** By
`spinDensityAssumptions_iff_assumptions` this is the same statement as `assumptions_modelPdf`
for the induced density, whose nonnegativity is then a theorem rather than an assumption. -/
lemma spinDensityAssumptions_modelSpinDensity (Flavor : Type) (a b : ℕ) :
    SpinDensityAssumptions (modelSpinDensity Flavor a b) := by
  refine (spinDensityAssumptions_iff_assumptions _).mpr ?_
  have h : pdfOfSpinDensity (modelSpinDensity Flavor a b) = modelPdf Flavor a b := by
    funext i x Q2
    exact f1_modelSpinDensity Flavor a b i x Q2
  rw [h]
  exact assumptions_modelPdf Flavor a b

end PDF
end Parton
end Particles
end EpsilonEridani
