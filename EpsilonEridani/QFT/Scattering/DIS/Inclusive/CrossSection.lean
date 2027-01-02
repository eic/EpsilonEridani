/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.CrossSection
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Longitudinal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inclusive cross section, its inelasticity structure, and the reduced cross section

For unpolarised lepton-nucleon scattering through a vector/axial-vector exchange, with the lepton
mass neglected, the doubly differential inclusive cross section is

  `d²σ/dx dQ² = (K / (x Q²)) · [2 x y² F₁ + 2 (1 - y - M² x² y² / Q²) F₂ ∓ Y₋ x F₃]`,

where `M` is the target mass, `K` is the exchange-dependent flux factor (`K = 2π α² / Q²` for
pure photon exchange) and

  `Y₊ := 1 + (1 - y)²`,  `Y₋ := 1 - (1 - y)²`.

This file defines the bracket (`crossSectionBracket`), the cross section built from it
(`dSigmaDxDQ2`), the angular weight of a parton density in it at fixed helicities
(`partonAngularWeight`) and the reduced cross section `σ_r := bracket / Y₊` (`reducedCrossSection`),
and proves the algebraic facts about the inelasticity dependence on which the extraction of
structure functions from measured cross sections rests. The bracket and the cross section are
linear in the structure functions (`crossSectionBracket_add`, `crossSectionBracket_const_mul`),
and depend on the sign `s` only through the parity-odd term
(`crossSectionBracket_eq_sign_zero_sub`), so not at all when `F₃ = 0`
(`crossSectionBracket_F3_zero`, `dSigmaDxDQ2_F3_zero`).

## Main results

* `crossSectionBracket_eq_FL`: the bracket in terms of the longitudinal structure function
  `F_L = F₂ - 2 x F₁`, `Y₊ F₂ ∓ Y₋ x F₃ - y² F_L - (2 M² x² y² / Q²) F₂`, exactly; at `M = 0`
  the last term vanishes and this is the familiar `Y₊ F₂ ∓ Y₋ x F₃ - y² F_L`. The target
  mass enters only through the last term.
* `crossSectionBracket_of_isCallanGross`: on a Callan-Gross pair the longitudinal term drops out
  and the bracket is `(Y₊ - 2 M² x² y² / Q²) F₂ - s Y₋ x F₃`.
* `Yplus_eq_two_mul_yFactor` and `dSigmaDxDQ2_eq_loNCdSigma`: for photon exchange, no parity-odd
  term, zero target mass and the Callan-Gross relation, `dSigmaDxDQ2` is the leading-order
  cross section `loNCdSigma`.
* `Yminus_le_Yplus`, `one_le_Yplus`, `Yminus_le_two_mul`: the inelasticity inequalities. They
  are sharp: `Y₊ - Y₋ = 2 (1 - y)²` (`Yplus_sub_Yminus`), so the parity-odd coefficient reaches
  the parity-even one at `y = 1`.
* `abs_mul_Yminus_mul_sqrt_le`: the finite-target-mass form `|s Y₋ √(1 + G)| ≤ Y₊ + G y² / 2`,
  sharp on the kinematic boundary (`sq_Yplus_add_sub_mul_sq_Yminus`).
* `reducedCrossSection_eq_FL`: `σ_r` in terms of `F_L`, exactly in the target mass; at `M = 0`
  the target-mass term vanishes and it is `F₂ ∓ (Y₋ / Y₊) x F₃ - (y² / Y₊) F_L`.
* `reducedCrossSection_eq_F2_iff`: `σ_r = F₂` exactly when the parity-odd, longitudinal and
  target-mass contributions sum to zero; at `M = 0`, exactly when `±Y₋ x F₃ + y² F_L = 0`. In
  particular `σ_r = F₂` at `y = 0` (`reducedCrossSection_zero_inelasticity`,
  `tendsto_reducedCrossSection_nhds_zero_nhds_F2`).
* `F2_eq_and_mul_F3_eq_and_FL_eq_of_forall_reducedCrossSection_eq`: **separation of the
  structure functions.** At fixed `(x, Q²)`, with a non-zero beam-charge sign, the reduced cross
  sections at three distinct inelasticities determine `F₂`, `x F₃` and `F_L`: the `3 × 3` matrix
  of their inelasticity coefficients (`separationMatrix`) has determinant
  `4 s (y₁ - y₀)(y₂ - y₀)(y₂ - y₁)` (`det_separationMatrix`), independent of `x` and `M`.
  With also `x ≠ 0`, they determine `F₁`, `F₂` and `F₃`, and every triple of values is attained
  (`existsUnique_reducedCrossSection_eq`).

## Conventions

`x`, `y`, `Q²` are the invariants of `Kinematics.DisKinematics` and the structure functions are
the dimensionless ones, with `F₂` in the physical normalisation of `Tensors.Longitudinal`. The
real parameter `s` is the sign of the parity-odd term: `s = 1` for a positron or antineutrino
beam and `s = -1` for an electron or neutrino beam; a consumer may put another sign in this
slot, as `PVES.CrossSection.neutralCurrent` puts the beam helicity there. Nothing here
constrains `s` to `±1`; most results need only `s ≠ 0`, and the domination bound
`abs_mul_Yminus_mul_sqrt_le` needs `|s| ≤ 1`. The flux factor `K` is an argument, since its
propagator content depends on the exchanged boson.

## References

* Particle Data Group, *Review of Particle Physics*, section "Structure functions",
  for the target-mass-exact form of the bracket.
* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press
  (2004), ch. 4.
* H1 and ZEUS Collaborations, *Combination of measurements of inclusive deep inelastic
  e±p scattering cross sections and QCD analysis of HERA data*, Eur. Phys. J. C **75** (2015)
  580, for the reduced cross section.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Inclusive

open Filter Topology
open Tensors.Longitudinal (FL IsCallanGross)

/-!
## The inelasticity factors `Y₊` and `Y₋`
-/

/-- The inelasticity factor `Y₊ := 1 + (1 - y)²` multiplying `F₂` in the inclusive cross
section. -/
def Yplus (y : ℝ) : ℝ := 1 + (1 - y) ^ 2

/-- The inelasticity factor `Y₋ := 1 - (1 - y)²` multiplying the parity-odd term `x F₃` in the
inclusive cross section. -/
def Yminus (y : ℝ) : ℝ := 1 - (1 - y) ^ 2

lemma Yplus_def (y : ℝ) : Yplus y = 1 + (1 - y) ^ 2 := (rfl)

lemma Yminus_def (y : ℝ) : Yminus y = 1 - (1 - y) ^ 2 := (rfl)

@[simp] lemma Yplus_zero : Yplus 0 = 2 := by norm_num [Yplus_def]

@[simp] lemma Yminus_zero : Yminus 0 = 0 := by norm_num [Yminus_def]

@[simp] lemma Yplus_one : Yplus 1 = 1 := by norm_num [Yplus_def]

@[simp] lemma Yminus_one : Yminus 1 = 1 := by norm_num [Yminus_def]

/-- `Y₊` is twice the leading-order inelasticity factor `yFactor`. -/
lemma Yplus_eq_two_mul_yFactor (y : ℝ) : Yplus y = 2 * yFactor y := by
  rw [Yplus_def, two_mul_yFactor]

/-- `Y₋ = y (2 - y)`. -/
lemma Yminus_eq_mul (y : ℝ) : Yminus y = y * (2 - y) := by
  rw [Yminus_def]
  ring

lemma Yplus_add_Yminus (y : ℝ) : Yplus y + Yminus y = 2 := by
  rw [Yplus_def, Yminus_def]
  ring

lemma Yplus_sub_Yminus (y : ℝ) : Yplus y - Yminus y = 2 * (1 - y) ^ 2 := by
  rw [Yplus_def, Yminus_def]
  ring

/-- `Y₊ - y² = 2 (1 - y)`: the longitudinal weight `y² / Y₊` is below one exactly when `y < 1`
and reaches one at `y = 1`. -/
lemma Yplus_sub_sq (y : ℝ) : Yplus y - y ^ 2 = 2 * (1 - y) := by
  rw [Yplus_def]
  ring

lemma one_le_Yplus (y : ℝ) : 1 ≤ Yplus y := by
  have := yFactor_ge_half y
  rw [Yplus_eq_two_mul_yFactor]
  linarith

lemma Yplus_pos (y : ℝ) : 0 < Yplus y := lt_of_lt_of_le one_pos (one_le_Yplus y)

lemma Yplus_ne_zero (y : ℝ) : Yplus y ≠ 0 := (Yplus_pos y).ne'

/-- The weight `y² / Y₊` of the longitudinal structure function in the reduced cross section is
non-negative. -/
lemma sq_div_Yplus_nonneg (y : ℝ) : 0 ≤ y ^ 2 / Yplus y :=
  div_nonneg (sq_nonneg y) (Yplus_pos y).le

@[fun_prop] lemma continuous_Yplus : Continuous Yplus := by
  simp only [funext Yplus_def]
  fun_prop

@[fun_prop] lemma continuous_Yminus : Continuous Yminus := by
  simp only [funext Yminus_def]
  fun_prop

/-- The parity-odd inelasticity factor never exceeds the parity-even one, for every real `y`;
equality holds only at `y = 1` (`Yplus_sub_Yminus`). -/
lemma Yminus_le_Yplus (y : ℝ) : Yminus y ≤ Yplus y := by
  linarith [Yplus_sub_Yminus y, sq_nonneg (1 - y)]

lemma Yminus_le_one (y : ℝ) : Yminus y ≤ 1 := by
  rw [Yminus_def]
  linarith [sq_nonneg (1 - y)]

/-- `Y₋ ≤ 2 y`: the parity-odd term is suppressed linearly at small inelasticity, while
`Y₊ ≥ 1` (`one_le_Yplus`). -/
lemma Yminus_le_two_mul (y : ℝ) : Yminus y ≤ 2 * y := by
  rw [Yminus_eq_mul]
  nlinarith [sq_nonneg y]

lemma Yminus_nonneg {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ 2) : 0 ≤ Yminus y := by
  rw [Yminus_eq_mul]
  exact mul_nonneg h0 (by linarith)

/-- The square of `Y₊ + G y² / 2` exceeds `(1 + G)` times the square of `Y₋` by the perfect
square `4 (1 - y - G y² / 4)²`. With `G = 4 M² x² / Q²` the defect vanishes exactly on the
kinematic boundary `1 - y - M² x² y² / Q² = 0`; at `G = 0` it is `Yplus_sub_Yminus` multiplied
by `Y₊ + Y₋ = 2`. -/
lemma sq_Yplus_add_sub_mul_sq_Yminus (y G : ℝ) :
    (Yplus y + G * y ^ 2 / 2) ^ 2 - (1 + G) * Yminus y ^ 2
      = (2 * (1 - y - G * y ^ 2 / 4)) ^ 2 := by
  rw [Yplus_def, Yminus_def]
  ring

/-- **The parity-odd inelasticity coefficient is dominated at finite target mass.** For
`G ≥ 0` (in the cross section `G = 4 M² x² / Q²`) and a parity-odd sign `|s| ≤ 1`,
`|s Y₋ √(1 + G)| ≤ Y₊ + G y² / 2` for every real `y`, with equality for `|s| = 1` on the
kinematic boundary (`sq_Yplus_add_sub_mul_sq_Yminus`). -/
lemma abs_mul_Yminus_mul_sqrt_le {s : ℝ} (hs : |s| ≤ 1) (y : ℝ) {G : ℝ} (hG : 0 ≤ G) :
    |s * Yminus y * Real.sqrt (1 + G)| ≤ Yplus y + G * y ^ 2 / 2 := by
  have hA : 0 ≤ Yplus y + G * y ^ 2 / 2 := add_nonneg (Yplus_pos y).le (by positivity)
  have hYr : |Yminus y * Real.sqrt (1 + G)| ≤ Yplus y + G * y ^ 2 / 2 := by
    refine abs_le_of_sq_le_sq ?_ hA
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [sq_Yplus_add_sub_mul_sq_Yminus y G, sq_nonneg (2 * (1 - y - G * y ^ 2 / 4))]
  rw [mul_assoc, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hYr

/-!
## The cross-section bracket and the cross section
-/

/-- The bracket of the inclusive cross section `d²σ/dx dQ²`,
`2 x y² F₁ + 2 (1 - y - M² x² y² / Q²) F₂ - s Y₋ x F₃`, exact in the target mass `M`, at Bjorken
variable `x`, virtuality `Q²` and inelasticity `y`. The sign `s` of the parity-odd term is `1`
for a positron or antineutrino beam and `-1` for an electron or neutrino beam; a consumer may put
another sign here, as `PVES.CrossSection.neutralCurrent` puts the beam helicity in this slot. -/
def crossSectionBracket (M s x Q2 y F1 F2 F3 : ℝ) : ℝ :=
  2 * x * y ^ 2 * F1 + 2 * (1 - y - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * F2 - s * Yminus y * (x * F3)

lemma crossSectionBracket_def (M s x Q2 y F1 F2 F3 : ℝ) :
    crossSectionBracket M s x Q2 y F1 F2 F3 =
      2 * x * y ^ 2 * F1 + 2 * (1 - y - M ^ 2 * x ^ 2 * y ^ 2 / Q2) * F2
        - s * Yminus y * (x * F3) := (rfl)

/-- At vanishing inelasticity the bracket is `2 F₂`. -/
@[simp] lemma crossSectionBracket_zero_inelasticity (M s x Q2 F1 F2 F3 : ℝ) :
    crossSectionBracket M s x Q2 0 F1 F2 F3 = 2 * F2 := by
  simp [crossSectionBracket_def]

/-- The bracket depends on the sign `s` only through its parity-odd term: it is the parity-even
bracket, at `s = 0` and `F₃ = 0`, minus `s Y₋ x F₃`. -/
lemma crossSectionBracket_eq_sign_zero_sub (M s x Q2 y F1 F2 F3 : ℝ) :
    crossSectionBracket M s x Q2 y F1 F2 F3 =
      crossSectionBracket M 0 x Q2 y F1 F2 0 - s * Yminus y * (x * F3) := by
  simp only [crossSectionBracket_def]
  ring

/-- Reversing the sign `s` of the parity-odd term is the same as negating `F₃`. -/
lemma crossSectionBracket_neg_sign (M s x Q2 y F1 F2 F3 : ℝ) :
    crossSectionBracket M (-s) x Q2 y F1 F2 F3 = crossSectionBracket M s x Q2 y F1 F2 (-F3) := by
  simp only [crossSectionBracket_def]
  ring

/-- Without a parity-odd structure function the bracket does not depend on the sign `s`: it is
the parity-even bracket at `s = 0`. -/
lemma crossSectionBracket_F3_zero (M s x Q2 y F1 F2 : ℝ) :
    crossSectionBracket M s x Q2 y F1 F2 0 = crossSectionBracket M 0 x Q2 y F1 F2 0 := by
  rw [crossSectionBracket_eq_sign_zero_sub M s]
  simp

/-- The bracket is additive in the structure functions. -/
lemma crossSectionBracket_add (M s x Q2 y F1 F2 F3 G1 G2 G3 : ℝ) :
    crossSectionBracket M s x Q2 y (F1 + G1) (F2 + G2) (F3 + G3) =
      crossSectionBracket M s x Q2 y F1 F2 F3 + crossSectionBracket M s x Q2 y G1 G2 G3 := by
  simp only [crossSectionBracket_def]
  ring

/-- The bracket is homogeneous in the structure functions. -/
lemma crossSectionBracket_const_mul (M s x Q2 y c F1 F2 F3 : ℝ) :
    crossSectionBracket M s x Q2 y (c * F1) (c * F2) (c * F3) =
      c * crossSectionBracket M s x Q2 y F1 F2 F3 := by
  simp only [crossSectionBracket_def]
  ring

/-- The bracket vanishes when all three structure functions vanish. -/
@[simp] lemma crossSectionBracket_zero (M s x Q2 y : ℝ) :
    crossSectionBracket M s x Q2 y 0 0 0 = 0 := by
  simp [crossSectionBracket_def]

/-- **The bracket in terms of `F_L`.** Trading `F₁` for the longitudinal structure function
`F_L = F₂ - 2 x F₁` gives the familiar `Y₊ F₂ ∓ Y₋ x F₃ - y² F_L` plus the target-mass term
`-(2 M² x² y² / Q²) F₂`, exactly. -/
theorem crossSectionBracket_eq_FL (M s x Q2 y F1 F2 F3 : ℝ) :
    crossSectionBracket M s x Q2 y F1 F2 F3 =
      Yplus y * F2 - s * Yminus y * (x * F3) - y ^ 2 * FL x F1 F2
        - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 * F2 := by
  rw [crossSectionBracket_def, Yplus_def]
  unfold FL
  ring

/-- **The bracket of a Callan-Gross pair.** When `F₂ = 2 x F₁`, the bracket is
`(Y₊ - 2 M² x² y² / Q²) F₂ - s Y₋ x F₃`, for every sign `s`: the longitudinal term of
`crossSectionBracket_eq_FL` drops out. -/
theorem crossSectionBracket_of_isCallanGross {M s x Q2 y F1 F2 F3 : ℝ}
    (h : IsCallanGross x F1 F2) :
    crossSectionBracket M s x Q2 y F1 F2 F3 =
      (Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2) * F2 - s * Yminus y * (x * F3) := by
  rw [crossSectionBracket_def, Yplus_def, (Tensors.Longitudinal.isCallanGross_iff x F1 F2).1 h]
  ring

/-- The angular weight of a massless quark or antiquark density in the leading-order cross section,
for a beam lepton of definite helicity: `1 - μ` when the lepton and the struck parton have equal
helicities (`same = true`) and `(1 - y)² - μ` when they have opposite helicities. The term
`μ = M² x² y² / Q²` is the target-mass term of `crossSectionBracket`. -/
def partonAngularWeight (M x Q2 y : ℝ) (same : Bool) : ℝ :=
  (if same then 1 else (1 - y) ^ 2) - M ^ 2 * x ^ 2 * y ^ 2 / Q2

/-- The angular weight of a parton density unfolded. -/
lemma partonAngularWeight_def (M x Q2 y : ℝ) (same : Bool) :
    partonAngularWeight M x Q2 y same =
      (if same then 1 else (1 - y) ^ 2) - M ^ 2 * x ^ 2 * y ^ 2 / Q2 := (rfl)

/-- For equal helicities the angular weight is `1 - μ`. -/
@[simp] lemma partonAngularWeight_true (M x Q2 y : ℝ) :
    partonAngularWeight M x Q2 y true = 1 - M ^ 2 * x ^ 2 * y ^ 2 / Q2 := by
  simp [partonAngularWeight_def]

/-- For opposite helicities the angular weight is `(1 - y)² - μ`. -/
@[simp] lemma partonAngularWeight_false (M x Q2 y : ℝ) :
    partonAngularWeight M x Q2 y false = (1 - y) ^ 2 - M ^ 2 * x ^ 2 * y ^ 2 / Q2 := by
  simp [partonAngularWeight_def]

/-- The sum of the two angular weights is the coefficient `Y₊ - 2 M² x² y² / Q²` of `F₂` in the
bracket of a Callan-Gross pair (`crossSectionBracket_of_isCallanGross`). -/
lemma partonAngularWeight_true_add_false (M x Q2 y : ℝ) :
    partonAngularWeight M x Q2 y true + partonAngularWeight M x Q2 y false =
      Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 := by
  rw [partonAngularWeight_true, partonAngularWeight_false, Yplus_def]
  ring

/-- For either value of the helicity label `h`, the angular weights at `!h` and at `h` add up to the
coefficient `Y₊ - 2 M² x² y² / Q²` of `F₂` in the bracket of a Callan-Gross pair. -/
lemma partonAngularWeight_not_add_self (M x Q2 y : ℝ) (h : Bool) :
    partonAngularWeight M x Q2 y (!h) + partonAngularWeight M x Q2 y h =
      Yplus y - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 := by
  rw [← partonAngularWeight_true_add_false]
  cases h
  · rw [Bool.not_false]
  · rw [Bool.not_true, add_comm]

/-- The difference of the two angular weights is the parity-odd inelasticity factor `Y₋`, without a
target-mass term. -/
lemma partonAngularWeight_true_sub_false (M x Q2 y : ℝ) :
    partonAngularWeight M x Q2 y true - partonAngularWeight M x Q2 y false = Yminus y := by
  rw [partonAngularWeight_true, partonAngularWeight_false, Yminus_def]
  ring

/-- The inclusive cross section `d²σ/dx dQ² = (K / (x Q²)) · bracket` for an exchange with flux
factor `K`; for pure photon exchange `K = 2π α² / Q²`. In terms of `F_L` see
`dSigmaDxDQ2_eq_FL`. -/
def dSigmaDxDQ2 (K M s x Q2 y F1 F2 F3 : ℝ) : ℝ :=
  K / (x * Q2) * crossSectionBracket M s x Q2 y F1 F2 F3

lemma dSigmaDxDQ2_def (K M s x Q2 y F1 F2 F3 : ℝ) :
    dSigmaDxDQ2 K M s x Q2 y F1 F2 F3 = K / (x * Q2) * crossSectionBracket M s x Q2 y F1 F2 F3 :=
  (rfl)

/-- The inclusive cross section is additive in the structure functions. -/
lemma dSigmaDxDQ2_add (K M s x Q2 y F1 F2 F3 G1 G2 G3 : ℝ) :
    dSigmaDxDQ2 K M s x Q2 y (F1 + G1) (F2 + G2) (F3 + G3) =
      dSigmaDxDQ2 K M s x Q2 y F1 F2 F3 + dSigmaDxDQ2 K M s x Q2 y G1 G2 G3 := by
  rw [dSigmaDxDQ2_def, dSigmaDxDQ2_def, dSigmaDxDQ2_def, crossSectionBracket_add, mul_add]

/-- The inclusive cross section is homogeneous in the structure functions. -/
lemma dSigmaDxDQ2_const_mul (K M s x Q2 y c F1 F2 F3 : ℝ) :
    dSigmaDxDQ2 K M s x Q2 y (c * F1) (c * F2) (c * F3) =
      c * dSigmaDxDQ2 K M s x Q2 y F1 F2 F3 := by
  rw [dSigmaDxDQ2_def, dSigmaDxDQ2_def, crossSectionBracket_const_mul, mul_left_comm]

/-- The inclusive cross section vanishes when all three structure functions vanish. -/
@[simp] lemma dSigmaDxDQ2_zero (K M s x Q2 y : ℝ) :
    dSigmaDxDQ2 K M s x Q2 y 0 0 0 = 0 := by
  rw [dSigmaDxDQ2_def, crossSectionBracket_zero, mul_zero]

/-- Reversing the sign `s` of the parity-odd term of the inclusive cross section is the same as
negating `F₃`. -/
lemma dSigmaDxDQ2_neg_sign (K M s x Q2 y F1 F2 F3 : ℝ) :
    dSigmaDxDQ2 K M (-s) x Q2 y F1 F2 F3 = dSigmaDxDQ2 K M s x Q2 y F1 F2 (-F3) := by
  rw [dSigmaDxDQ2_def, dSigmaDxDQ2_def, crossSectionBracket_neg_sign]

/-- Without a parity-odd structure function the inclusive cross section does not depend on the
sign `s`: it is the cross section at `s = 0`. -/
lemma dSigmaDxDQ2_F3_zero (K M s x Q2 y F1 F2 : ℝ) :
    dSigmaDxDQ2 K M s x Q2 y F1 F2 0 = dSigmaDxDQ2 K M 0 x Q2 y F1 F2 0 := by
  rw [dSigmaDxDQ2_def, dSigmaDxDQ2_def, crossSectionBracket_F3_zero M s]

/-- **The inclusive cross section in terms of `F_L`.** The bracket's `F_L` form
(`crossSectionBracket_eq_FL`) scaled by the flux factor, exactly in the target mass. -/
theorem dSigmaDxDQ2_eq_FL (K M s x Q2 y F1 F2 F3 : ℝ) :
    dSigmaDxDQ2 K M s x Q2 y F1 F2 F3 =
      K / (x * Q2) * (Yplus y * F2 - s * Yminus y * (x * F3) - y ^ 2 * FL x F1 F2
        - 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 * F2) := by
  rw [dSigmaDxDQ2_def, crossSectionBracket_eq_FL]

/-- At vanishing inelasticity the inclusive cross section is `(K / (x Q²)) · 2 F₂`. -/
@[simp] lemma dSigmaDxDQ2_zero_inelasticity (K M s x Q2 F1 F2 F3 : ℝ) :
    dSigmaDxDQ2 K M s x Q2 0 F1 F2 F3 = K / (x * Q2) * (2 * F2) := by
  rw [dSigmaDxDQ2_def, crossSectionBracket_zero_inelasticity]

/-- **Compatibility with the leading-order cross section.** For photon exchange
(`K = 2π α² / Q²`), with no parity-odd term, zero target mass and the Callan-Gross relation,
the inclusive cross section is `loNCdSigma`. -/
theorem dSigmaDxDQ2_eq_loNCdSigma (α s x Q2 y F1 F2 : ℝ) (h : IsCallanGross x F1 F2) :
    dSigmaDxDQ2 (2 * Real.pi * α ^ 2 / Q2) 0 s x Q2 y F1 F2 0 = loNCdSigma α x Q2 y F2 := by
  unfold IsCallanGross at h
  rw [dSigmaDxDQ2_eq_FL, h, Yplus_eq_two_mul_yFactor, loNCdSigma]
  ring

/-!
## The reduced cross section
-/

/-- The reduced cross section `σ_r := bracket / Y₊`, so that `d²σ/dx dQ² = (K / (x Q²)) Y₊ σ_r`
(`dSigmaDxDQ2_eq_mul_reducedCrossSection`). In terms of `F_L` see `reducedCrossSection_eq_FL`;
at zero target mass its target-mass term vanishes. -/
def reducedCrossSection (M s x Q2 y F1 F2 F3 : ℝ) : ℝ :=
  crossSectionBracket M s x Q2 y F1 F2 F3 / Yplus y

lemma reducedCrossSection_def (M s x Q2 y F1 F2 F3 : ℝ) :
    reducedCrossSection M s x Q2 y F1 F2 F3 =
      crossSectionBracket M s x Q2 y F1 F2 F3 / Yplus y := (rfl)

/-- The reduced cross section is well posed for every inelasticity, since `Y₊ > 0`: it
recovers the bracket. -/
lemma Yplus_mul_reducedCrossSection (M s x Q2 y F1 F2 F3 : ℝ) :
    Yplus y * reducedCrossSection M s x Q2 y F1 F2 F3 =
      crossSectionBracket M s x Q2 y F1 F2 F3 := by
  rw [reducedCrossSection_def, mul_div_cancel₀ _ (Yplus_ne_zero y)]

lemma dSigmaDxDQ2_eq_mul_reducedCrossSection (K M s x Q2 y F1 F2 F3 : ℝ) :
    dSigmaDxDQ2 K M s x Q2 y F1 F2 F3 =
      K / (x * Q2) * Yplus y * reducedCrossSection M s x Q2 y F1 F2 F3 := by
  rw [mul_assoc, Yplus_mul_reducedCrossSection, dSigmaDxDQ2_def]

/-- **The reduced cross section in terms of `F_L`**, exactly in the target mass:
`σ_r = F₂ ∓ (Y₋ / Y₊) x F₃ - (y² / Y₊) F_L - (2 M² x² y² / (Q² Y₊)) F₂`. -/
theorem reducedCrossSection_eq_FL (M s x Q2 y F1 F2 F3 : ℝ) :
    reducedCrossSection M s x Q2 y F1 F2 F3 =
      F2 - s * (Yminus y / Yplus y) * (x * F3) - y ^ 2 / Yplus y * FL x F1 F2
        - 2 * M ^ 2 * x ^ 2 * y ^ 2 / (Q2 * Yplus y) * F2 := by
  rw [reducedCrossSection_def, crossSectionBracket_eq_FL]
  field_simp [Yplus_ne_zero y]

/-- `σ_r = F₂` exactly when the parity-odd, longitudinal and target-mass contributions sum to
zero. -/
theorem reducedCrossSection_eq_F2_iff (M s x Q2 y F1 F2 F3 : ℝ) :
    reducedCrossSection M s x Q2 y F1 F2 F3 = F2 ↔
      s * Yminus y * (x * F3) + y ^ 2 * FL x F1 F2 + 2 * M ^ 2 * x ^ 2 * y ^ 2 / Q2 * F2
        = 0 := by
  rw [reducedCrossSection_def, div_eq_iff (Yplus_ne_zero y), crossSectionBracket_eq_FL]
  constructor <;> intro h <;> linarith

/-- At vanishing inelasticity the reduced cross section is `F₂`. -/
@[simp] theorem reducedCrossSection_zero_inelasticity (M s x Q2 F1 F2 F3 : ℝ) :
    reducedCrossSection M s x Q2 0 F1 F2 F3 = F2 := by
  rw [reducedCrossSection_eq_F2_iff]
  simp

@[fun_prop]
theorem continuous_reducedCrossSection (M s x Q2 F1 F2 F3 : ℝ) :
    Continuous fun y => reducedCrossSection M s x Q2 y F1 F2 F3 := by
  have h : Continuous fun y => crossSectionBracket M s x Q2 y F1 F2 F3 := by
    simp only [crossSectionBracket_def]
    fun_prop
  simp only [reducedCrossSection_def]
  exact h.div continuous_Yplus Yplus_ne_zero

/-- As `y → 0` the reduced cross section tends to `F₂`. -/
theorem tendsto_reducedCrossSection_nhds_zero_nhds_F2 (M s x Q2 F1 F2 F3 : ℝ) :
    Tendsto (fun y => reducedCrossSection M s x Q2 y F1 F2 F3) (𝓝 0) (𝓝 F2) := by
  simpa using (continuous_reducedCrossSection M s x Q2 F1 F2 F3).tendsto 0

/-!
## Separation of `F₂`, `x F₃`, `F_L` from three inelasticities
-/

/-- The matrix of inelasticity coefficients of the bracket at three inelasticities `y i`: row
`i` holds the coefficients of `(F₂, x F₃, F_L)` in `crossSectionBracket M s x Q2 (y i)`
(`separationMatrix_mulVec`). -/
def separationMatrix (M s x Q2 : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i =>
    ![Yplus (y i) - 2 * M ^ 2 * x ^ 2 * y i ^ 2 / Q2, -(s * Yminus (y i)), -y i ^ 2]

@[simp] lemma separationMatrix_apply (M s x Q2 : ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    separationMatrix M s x Q2 y i j =
      ![Yplus (y i) - 2 * M ^ 2 * x ^ 2 * y i ^ 2 / Q2, -(s * Yminus (y i)), -y i ^ 2] j :=
  (rfl)

theorem separationMatrix_mulVec (M s x Q2 : ℝ) (y : Fin 3 → ℝ) (F1 F2 F3 : ℝ) (i : Fin 3) :
    (separationMatrix M s x Q2 y).mulVec ![F2, x * F3, FL x F1 F2] i =
      crossSectionBracket M s x Q2 (y i) F1 F2 F3 := by
  rw [crossSectionBracket_eq_FL]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, separationMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The determinant of the separation matrix: `4 s` times the Vandermonde determinant of the
three inelasticities, independent of the target mass and of `x`. -/
theorem det_separationMatrix (M s x Q2 : ℝ) (y : Fin 3 → ℝ) :
    (separationMatrix M s x Q2 y).det =
      4 * s * ((y 1 - y 0) * (y 2 - y 0) * (y 2 - y 1)) := by
  rw [Matrix.det_fin_three]
  simp only [separationMatrix_apply, Yplus_def, Yminus_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem det_separationMatrix_ne_zero {M s x Q2 : ℝ} {y : Fin 3 → ℝ} (hs : s ≠ 0)
    (hy : Function.Injective y) : (separationMatrix M s x Q2 y).det ≠ 0 := by
  have h10 : y 1 - y 0 ≠ 0 := sub_ne_zero.2 (hy.ne (by decide))
  have h20 : y 2 - y 0 ≠ 0 := sub_ne_zero.2 (hy.ne (by decide))
  have h21 : y 2 - y 1 ≠ 0 := sub_ne_zero.2 (hy.ne (by decide))
  rw [det_separationMatrix]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hs) (mul_ne_zero (mul_ne_zero h10 h20) h21)

lemma isUnit_separationMatrix {M s x Q2 : ℝ} {y : Fin 3 → ℝ} (hs : s ≠ 0)
    (hy : Function.Injective y) : IsUnit (separationMatrix M s x Q2 y) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_separationMatrix_ne_zero hs hy))

/-- **Separation of the structure functions.** At fixed `(x, Q²)` with `s ≠ 0`, the reduced
cross sections at three distinct inelasticities determine `F₂`, `x F₃` and `F_L`. No condition
on `x` or on the target mass is needed. -/
theorem F2_eq_and_mul_F3_eq_and_FL_eq_of_forall_reducedCrossSection_eq {M s x Q2 : ℝ}
    {y : Fin 3 → ℝ} (hs : s ≠ 0) (hy : Function.Injective y) {F1 F2 F3 F1' F2' F3' : ℝ}
    (h : ∀ i, reducedCrossSection M s x Q2 (y i) F1 F2 F3 =
      reducedCrossSection M s x Q2 (y i) F1' F2' F3') :
    F2 = F2' ∧ x * F3 = x * F3' ∧ FL x F1 F2 = FL x F1' F2' := by
  have := Matrix.mulVec_injective_iff_isUnit.2 (isUnit_separationMatrix (M := M) (x := x)
    (Q2 := Q2) hs hy) (a₁ := ![F2, x * F3, FL x F1 F2]) (a₂ := ![F2', x * F3', FL x F1' F2'])
    (funext fun i => by
      rw [separationMatrix_mulVec, separationMatrix_mulVec, ← Yplus_mul_reducedCrossSection,
        ← Yplus_mul_reducedCrossSection, h])
  exact ⟨congrFun this 0, congrFun this 1, congrFun this 2⟩

/-- The reduced cross sections at three distinct inelasticities determine `F₁`, `F₂` and `F₃`,
given `x ≠ 0` and `s ≠ 0`. -/
theorem eq_of_forall_reducedCrossSection_eq {M s x Q2 : ℝ} {y : Fin 3 → ℝ} (hs : s ≠ 0) (hx : x ≠ 0)
    (hy : Function.Injective y) {F1 F2 F3 F1' F2' F3' : ℝ}
    (h : ∀ i, reducedCrossSection M s x Q2 (y i) F1 F2 F3 =
      reducedCrossSection M s x Q2 (y i) F1' F2' F3') :
    F1 = F1' ∧ F2 = F2' ∧ F3 = F3' := by
  obtain ⟨h2, h3, hL⟩ := F2_eq_and_mul_F3_eq_and_FL_eq_of_forall_reducedCrossSection_eq hs hy h
  refine ⟨mul_left_cancel₀ (mul_ne_zero two_ne_zero hx) ?_, h2, mul_left_cancel₀ hx h3⟩
  unfold FL at hL
  linarith

/-- **Separation of `F₁`, `F₂`, `F₃`.** At fixed `(x, Q²)` with `x ≠ 0` and `s ≠ 0`, for three
distinct inelasticities `y i` and any three values `σ i`, there is exactly one triple
`(F₁, F₂, F₃)` whose reduced cross sections at the `y i` are the `σ i`. -/
theorem existsUnique_reducedCrossSection_eq {M s x Q2 : ℝ} {y : Fin 3 → ℝ} (hs : s ≠ 0) (hx : x ≠ 0)
    (hy : Function.Injective y) (σ : Fin 3 → ℝ) :
    ∃! F : Fin 3 → ℝ, ∀ i, reducedCrossSection M s x Q2 (y i) (F 0) (F 1) (F 2) = σ i := by
  obtain ⟨G, hG⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    (isUnit_separationMatrix (M := M) (x := x) (Q2 := Q2) hs hy) fun i => Yplus (y i) * σ i
  have hG' : ![G 0, x * (G 1 / x), FL x ((G 0 - G 2) / (2 * x)) (G 0)] = G := by
    ext j
    fin_cases j
    · rfl
    · exact mul_div_cancel₀ (G 1) hx
    · simp only [Fin.reduceFinMk, Matrix.cons_val, FL]
      field_simp
      ring
  have hex : ∀ i, reducedCrossSection M s x Q2 (y i) ((G 0 - G 2) / (2 * x)) (G 0) (G 1 / x)
      = σ i := fun i => by
    rw [reducedCrossSection_def, ← separationMatrix_mulVec, hG', hG,
      mul_div_cancel_left₀ _ (Yplus_ne_zero _)]
  refine ⟨![(G 0 - G 2) / (2 * x), G 0, G 1 / x], hex, fun F hF => ?_⟩
  obtain ⟨h1, h2, h3⟩ := eq_of_forall_reducedCrossSection_eq hs hx hy fun i => (hF i).trans
    (hex i).symm
  ext j
  fin_cases j
  exacts [h1, h2, h3]

end Inclusive
end DIS
end Scattering
end QFT
end EpsilonEridani
