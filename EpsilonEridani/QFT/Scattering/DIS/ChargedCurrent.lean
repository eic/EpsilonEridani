/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.DataStructures.Matrix.Diagonal
public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.Particles.Parton.PDF.Isospin
public import EpsilonEridani.QFT.Scattering.DIS.CrossSection
public import Mathlib.Analysis.Complex.Basic

/-!
# Charged-current structure functions in the quark-parton model

In charged-current deep-inelastic scattering the target absorbs a `W` boson. A `W⁻` (emitted by an
incoming electron, `e⁻ p → ν X`, or by an incoming antineutrino, `νbar p → e⁺ X`) turns an up-type
quark into a down-type quark and a down-type antiquark into an up-type antiquark. A `W⁺` (from
`e⁺ p → νbar X` or `ν p → e⁻ X`) does the reverse. The vertex joining the up-type flavour `i` to the
down-type flavour `j` carries the mixing-matrix entry `V i j`, so at leading order each channel
`i ↔ j` enters with the weight `‖V i j‖²`, and the structure functions of a target with parton
densities `f` are

* `F₂^{W⁻} = 2 x Σᵢⱼ ‖V i j‖² (u_i + dbar_j)` and `x F₃^{W⁻} = 2 x Σᵢⱼ ‖V i j‖² (u_i - dbar_j)`,
* `F₂^{W⁺} = 2 x Σᵢⱼ ‖V i j‖² (d_j + ubar_i)` and `x F₃^{W⁺} = 2 x Σᵢⱼ ‖V i j‖² (d_j - ubar_i)`,

where `u_i` is the density of the up-type quark `up i`, `d_j` that of the down-type quark
`down j`, and the bars denote antiquarks. The up-type and down-type flavours are indexed by
arbitrary finite types `ι` and `κ`, embedded in the target's flavour type by `up` and `down`, and
the mixing matrix `V : Matrix ι κ ℂ` is a parameter. It need not be square: below the charm
threshold the only active up-type flavour is `u`, and its row `(V_ud, V_us)` distributes the `W⁻`
over `d` and `s`.

Summing over the final-state flavour collapses the weights to the row sums `Σⱼ ‖V i j‖²` on the
quark side and the column sums `Σᵢ ‖V i j‖²` on the antiquark side (`f2CCMinusLO_eq_sum_add_sum`).
These weighted forms hold for every `V`, rectangular or not. When every row and every column of
`V` has unit norm, as for a unitary mixing matrix (which forces `V` to be square), the mixing
drops out of every inclusive structure function and the flavour-diagonal formulas hold:
`F₂^{W⁻} = 2 x (Σᵢ u_i + Σⱼ dbar_j)` (`f2CCMinusLO_eq_of_sum_norm_sq_eq_one`), which for the
four light flavours is the familiar `F₂^{e⁻p} = 2 x (u + c + dbar + sbar)`. No mixing,
`V = 1`, is the special case `f2CCMinusLO_one`.

The quark-parton model makes the following consequences exact at leading order.

* *Charge conjugation.* The `W⁺` structure functions of a target are the `W⁻` structure functions
  of its charge conjugate, with `x F₃` changing sign (`f2CCPlusLO_eq_f2CCMinusLO_chargeConj`,
  `xf3CCPlusLO_eq_neg_xf3CCMinusLO_chargeConj`).
* *Quark/antiquark separation.* `F₂ + x F₃` sees only quarks and `F₂ - x F₃` only antiquarks
  (`f2CCMinusLO_add_xf3CCMinusLO`, `f2CCMinusLO_sub_xf3CCMinusLO`, and their `W⁺` versions).
  The quark side of `W⁻` and the antiquark side of `W⁺` need only unit-norm rows of `V`, the other
  two sides only unit-norm columns, so for a rectangular `V` with unit-norm rows
  `F₂^{W⁻} + x F₃^{W⁻} = 4 x Σᵢ u_i` (`f2CCMinusLO_add_xf3CCMinusLO_eq_of_row_sum_norm_sq_eq_one`).
* *Positivity.* For `0 ≤ x` and non-negative quark and antiquark densities in the active
  channels, `F₂ ≥ 0` and `|x F₃| ≤ F₂`
  (`abs_xf3CCMinusLO_le_f2CCMinusLO`, `abs_xf3CCPlusLO_le_f2CCPlusLO`).
* *The sum-rule integrands.* `F₂^{W⁻} - F₂^{W⁺}` and `x F₃^{W⁻} + x F₃^{W⁺}` are combinations of
  valence densities, weighted by the squared norms of the rows and columns of `V`
  (`f2CCMinusLO_sub_f2CCPlusLO`, `xf3CCMinusLO_add_xf3CCPlusLO`). With unit-norm rows and columns,
  `F₂^{W⁻} - F₂^{W⁺} = 2 x (Σᵢ (u_i - ubar_i) - Σⱼ (d_j - dbar_j))`, the integrand of the Adler
  sum rule (`f2CCMinusLO_sub_f2CCPlusLO_eq_of_sum_norm_sq_eq_one`), and
  `x F₃^{W⁻} + x F₃^{W⁺} = 2 x (Σᵢ (u_i - ubar_i) + Σⱼ (d_j - dbar_j))`, a sum of valence
  densities (`xf3CCMinusLO_add_xf3CCPlusLO_eq_of_sum_norm_sq_eq_one`).
* *Agreement with the neutral current in the flavour-blind limit.* When the up-type and down-type
  flavours together are all the flavours, each exactly once, and the rows and columns of `V` have
  unit norm, the average of `F₂^{W⁻}` and `F₂^{W⁺}` is the neutral-current `F₂` with every charge
  equal to one (`f2CCMinusLO_add_f2CCPlusLO_eq_two_mul_f2LO`), so the two hard kernels are
  normalised the same way.
* *Relabelling.* Relabelling the flavours of the target along `σ` relabels the active flavours
  (`f2CCMinusLO_comap_map` and its siblings).
* *Isospin.* For a current joining one up-type flavour `u` to one down-type flavour `d`,
  exchanging `u` and `d` in the target exchanges the `W⁻` and `W⁺` structure functions
  (`f2CCPlusLO_speciesSwapFlavor`, `xf3CCPlusLO_speciesSwapFlavor` and their `W⁻` versions), so
  under exact isospin symmetry `F^{ν n} = F^{νbar p}`.

## Main definitions

* `f2CCMinusLO`, `xf3CCMinusLO`: `F₂` and `x F₃` for `W⁻` absorption.
* `f2CCPlusLO`, `xf3CCPlusLO`: `F₂` and `x F₃` for `W⁺` absorption.
* `wMinusSpecies`, `wPlusSpecies`: the parton species that absorb a `W⁻` and a `W⁺`, whose
  densities are the ones that enter the structure functions (`dependsOn_f2CCMinusLO` and its
  siblings). They are swapped by charge conjugation (`conj_mem_wMinusSpecies_iff`) and are
  disjoint exactly when no flavour is both up-type and down-type
  (`disjoint_wMinusSpecies_wPlusSpecies_iff`).

## References

* R. Devenish and A. Cooper-Sarkar, *Deep Inelastic Scattering*, Oxford University Press (2004),
  ch. 5.
* S. Navas et al. (Particle Data Group), *Review of Particle Physics*, Phys. Rev. D 110 (2024)
  030001, review *Structure functions*.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS

open Particles.Parton (Species)
open Particles.Parton.Species (quark antiquark)
open Particles.Parton.PDF (Pdf chargeConj chargeConj_apply comap comap_apply speciesSwapFlavor
  speciesSwapFlavor_eq_comap)

variable {Flavor ι κ : Type} [Fintype ι] [Fintype κ]

/-!
## The structure functions
-/

/-- The leading-order charged-current structure function `F₂` for absorption of a `W⁻` by a
target with parton densities `f`: `F₂^{W⁻} = 2 x Σᵢⱼ ‖V i j‖² (u_i + dbar_j)`. The `W⁻` is absorbed
on the up-type quark `up i` and on the down-type antiquark `down j`, each channel `i ↔ j` weighted
by the squared modulus of the mixing-matrix entry `V i j`. This is `F₂` for `e⁻ p` and `νbar p`
scattering. -/
def f2CCMinusLO (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (up i)) x Q2 + f (antiquark (down j)) x Q2)

/-- The leading-order charged-current structure function `x F₃` for absorption of a `W⁻`:
`x F₃^{W⁻} = 2 x Σᵢⱼ ‖V i j‖² (u_i - dbar_j)`. The quark and antiquark channels of `f2CCMinusLO`
enter with opposite signs. -/
def xf3CCMinusLO (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (up i)) x Q2 - f (antiquark (down j)) x Q2)

/-- The leading-order charged-current structure function `F₂` for absorption of a `W⁺` by a
target with parton densities `f`: `F₂^{W⁺} = 2 x Σᵢⱼ ‖V i j‖² (d_j + ubar_i)`. The `W⁺` is absorbed
on the down-type quark `down j` and on the up-type antiquark `up i`. This is `F₂` for `e⁺ p` and
`ν p` scattering. -/
def f2CCPlusLO (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (down j)) x Q2 + f (antiquark (up i)) x Q2)

/-- The leading-order charged-current structure function `x F₃` for absorption of a `W⁺`:
`x F₃^{W⁺} = 2 x Σᵢⱼ ‖V i j‖² (d_j - ubar_i)`. -/
def xf3CCPlusLO (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor)
    (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (down j)) x Q2 - f (antiquark (up i)) x Q2)

variable (V : Matrix ι κ ℂ) (up : ι → Flavor) (down : κ → Flavor) (f : Pdf (Species Flavor))
  (x Q2 : ℝ)

/-- The defining formula of `F₂^{W⁻}`, `2 x Σᵢⱼ ‖V i j‖² (u_i + dbar_j)`. -/
theorem f2CCMinusLO_def : f2CCMinusLO V up down f x Q2 =
    2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (up i)) x Q2 + f (antiquark (down j)) x Q2) :=
  (rfl)

/-- The defining formula of `x F₃^{W⁻}`, `2 x Σᵢⱼ ‖V i j‖² (u_i - dbar_j)`. -/
theorem xf3CCMinusLO_def : xf3CCMinusLO V up down f x Q2 =
    2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (up i)) x Q2 - f (antiquark (down j)) x Q2) :=
  (rfl)

/-- The defining formula of `F₂^{W⁺}`, `2 x Σᵢⱼ ‖V i j‖² (d_j + ubar_i)`. -/
theorem f2CCPlusLO_def : f2CCPlusLO V up down f x Q2 =
    2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (down j)) x Q2 + f (antiquark (up i)) x Q2) :=
  (rfl)

/-- The defining formula of `x F₃^{W⁺}`, `2 x Σᵢⱼ ‖V i j‖² (d_j - ubar_i)`. -/
theorem xf3CCPlusLO_def : xf3CCPlusLO V up down f x Q2 =
    2 * x * ∑ i, ∑ j, ‖V i j‖ ^ 2 * (f (quark (down j)) x Q2 - f (antiquark (up i)) x Q2) :=
  (rfl)

/-!
## Charge conjugation
-/

/-- **`F₂^{W⁺}` of a target is `F₂^{W⁻}` of its charge conjugate.** -/
theorem f2CCPlusLO_eq_f2CCMinusLO_chargeConj :
    f2CCPlusLO V up down f x Q2 = f2CCMinusLO V up down (chargeConj f) x Q2 := by
  simp only [f2CCPlusLO_def, f2CCMinusLO_def, chargeConj_apply, Species.conj_quark,
    Species.conj_antiquark, add_comm]

/-- **`x F₃` changes sign under charge conjugation.** `x F₃^{W⁺}` of a target is minus
`x F₃^{W⁻}` of its charge conjugate. -/
theorem xf3CCPlusLO_eq_neg_xf3CCMinusLO_chargeConj :
    xf3CCPlusLO V up down f x Q2 = -xf3CCMinusLO V up down (chargeConj f) x Q2 := by
  simp only [xf3CCPlusLO_def, xf3CCMinusLO_def, chargeConj_apply, Species.conj_quark,
    Species.conj_antiquark, ← mul_neg, ← Finset.sum_neg_distrib, neg_sub]

/-!
## Summing over the final-state flavour

A channel sum `Σᵢⱼ ‖V i j‖² (a_i ± b_j)` weights `a_i` by the squared norm of row `i` of `V` and
`b_j` by the squared norm of column `j`.
-/

/-- `F₂^{W⁻}` with the final-state flavour summed: each up-type quark is weighted by the squared
norm `Σⱼ ‖V i j‖²` of its row of `V`, and each down-type antiquark by the squared norm
`Σᵢ ‖V i j‖²` of its column. -/
theorem f2CCMinusLO_eq_sum_add_sum : f2CCMinusLO V up down f x Q2 =
    2 * x * (∑ i, (∑ j, ‖V i j‖ ^ 2) * f (quark (up i)) x Q2 +
      ∑ j, (∑ i, ‖V i j‖ ^ 2) * f (antiquark (down j)) x Q2) := by
  simp only [f2CCMinusLO_def, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => ‖V i j‖ ^ 2 * f (antiquark (down j)) x Q2)]

/-- `x F₃^{W⁻}` with the final-state flavour summed. -/
theorem xf3CCMinusLO_eq_sum_sub_sum : xf3CCMinusLO V up down f x Q2 =
    2 * x * (∑ i, (∑ j, ‖V i j‖ ^ 2) * f (quark (up i)) x Q2 -
      ∑ j, (∑ i, ‖V i j‖ ^ 2) * f (antiquark (down j)) x Q2) := by
  simp only [xf3CCMinusLO_def, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => ‖V i j‖ ^ 2 * f (antiquark (down j)) x Q2)]

/-- `F₂^{W⁺}` with the final-state flavour summed: each down-type quark is weighted by the squared
norm `Σᵢ ‖V i j‖²` of its column of `V`, and each up-type antiquark by the squared norm
`Σⱼ ‖V i j‖²` of its row. -/
theorem f2CCPlusLO_eq_sum_add_sum : f2CCPlusLO V up down f x Q2 =
    2 * x * (∑ j, (∑ i, ‖V i j‖ ^ 2) * f (quark (down j)) x Q2 +
      ∑ i, (∑ j, ‖V i j‖ ^ 2) * f (antiquark (up i)) x Q2) := by
  rw [f2CCPlusLO_eq_f2CCMinusLO_chargeConj, f2CCMinusLO_eq_sum_add_sum, add_comm]
  simp only [chargeConj_apply, Species.conj_quark, Species.conj_antiquark]

/-- `x F₃^{W⁺}` with the final-state flavour summed. -/
theorem xf3CCPlusLO_eq_sum_sub_sum : xf3CCPlusLO V up down f x Q2 =
    2 * x * (∑ j, (∑ i, ‖V i j‖ ^ 2) * f (quark (down j)) x Q2 -
      ∑ i, (∑ j, ‖V i j‖ ^ 2) * f (antiquark (up i)) x Q2) := by
  rw [xf3CCPlusLO_eq_neg_xf3CCMinusLO_chargeConj, xf3CCMinusLO_eq_sum_sub_sum, ← mul_neg, neg_sub]
  simp only [chargeConj_apply, Species.conj_quark, Species.conj_antiquark]

/-!
## Unit-norm rows and columns: the flavour-diagonal formulas
-/

variable {V}

/-- **The mixing drops out of `F₂^{W⁻}`.** When every row and every column of the mixing matrix
has unit norm, as for a unitary matrix, `F₂^{W⁻} = 2 x (Σᵢ u_i + Σⱼ dbar_j)`. For the four light
flavours this is `F₂^{e⁻p} = 2 x (u + c + dbar + sbar)`. -/
theorem f2CCMinusLO_eq_of_sum_norm_sq_eq_one (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) : f2CCMinusLO V up down f x Q2 =
      2 * x * (∑ i, f (quark (up i)) x Q2 + ∑ j, f (antiquark (down j)) x Q2) := by
  simp [f2CCMinusLO_eq_sum_add_sum, hrow, hcol]

/-- **The mixing drops out of `x F₃^{W⁻}`.** With unit-norm rows and columns,
`x F₃^{W⁻} = 2 x (Σᵢ u_i - Σⱼ dbar_j)`. -/
theorem xf3CCMinusLO_eq_of_sum_norm_sq_eq_one (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) : xf3CCMinusLO V up down f x Q2 =
      2 * x * (∑ i, f (quark (up i)) x Q2 - ∑ j, f (antiquark (down j)) x Q2) := by
  simp [xf3CCMinusLO_eq_sum_sub_sum, hrow, hcol]

/-- **The mixing drops out of `F₂^{W⁺}`.** With unit-norm rows and columns,
`F₂^{W⁺} = 2 x (Σⱼ d_j + Σᵢ ubar_i)`. For the four light flavours this is
`F₂^{e⁺p} = 2 x (d + s + ubar + cbar)`. -/
theorem f2CCPlusLO_eq_of_sum_norm_sq_eq_one (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) : f2CCPlusLO V up down f x Q2 =
      2 * x * (∑ j, f (quark (down j)) x Q2 + ∑ i, f (antiquark (up i)) x Q2) := by
  simp [f2CCPlusLO_eq_sum_add_sum, hrow, hcol]

/-- **The mixing drops out of `x F₃^{W⁺}`.** With unit-norm rows and columns,
`x F₃^{W⁺} = 2 x (Σⱼ d_j - Σᵢ ubar_i)`. -/
theorem xf3CCPlusLO_eq_of_sum_norm_sq_eq_one (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) : xf3CCPlusLO V up down f x Q2 =
      2 * x * (∑ j, f (quark (down j)) x Q2 - ∑ i, f (antiquark (up i)) x Q2) := by
  simp [xf3CCPlusLO_eq_sum_sub_sum, hrow, hcol]

section NoMixing

variable {n : Type} [Fintype n] [DecidableEq n] (up : n → Flavor) (down : n → Flavor)

/-- **`F₂^{W⁻}` without mixing.** With `V = 1` each up-type flavour `up i` is paired with the
down-type flavour `down i` of its generation: `F₂^{W⁻} = 2 x Σᵢ (u_i + dbar_i)`. -/
@[simp]
theorem f2CCMinusLO_one :
    f2CCMinusLO 1 up down f x Q2 =
      2 * x * ∑ i, (f (quark (up i)) x Q2 + f (antiquark (down i)) x Q2) := by
  rw [f2CCMinusLO_eq_of_sum_norm_sq_eq_one up down f x Q2 Matrix.sum_norm_sq_one_row_eq_one
    Matrix.sum_norm_sq_one_col_eq_one, Finset.sum_add_distrib]

/-- **`x F₃^{W⁻}` without mixing.** `x F₃^{W⁻} = 2 x Σᵢ (u_i - dbar_i)`. -/
@[simp]
theorem xf3CCMinusLO_one :
    xf3CCMinusLO 1 up down f x Q2 =
      2 * x * ∑ i, (f (quark (up i)) x Q2 - f (antiquark (down i)) x Q2) := by
  rw [xf3CCMinusLO_eq_of_sum_norm_sq_eq_one up down f x Q2 Matrix.sum_norm_sq_one_row_eq_one
    Matrix.sum_norm_sq_one_col_eq_one, Finset.sum_sub_distrib]

/-- **`F₂^{W⁺}` without mixing.** `F₂^{W⁺} = 2 x Σᵢ (d_i + ubar_i)`. -/
@[simp]
theorem f2CCPlusLO_one :
    f2CCPlusLO 1 up down f x Q2 =
      2 * x * ∑ i, (f (quark (down i)) x Q2 + f (antiquark (up i)) x Q2) := by
  rw [f2CCPlusLO_eq_of_sum_norm_sq_eq_one up down f x Q2 Matrix.sum_norm_sq_one_row_eq_one
    Matrix.sum_norm_sq_one_col_eq_one, Finset.sum_add_distrib]

/-- **`x F₃^{W⁺}` without mixing.** `x F₃^{W⁺} = 2 x Σᵢ (d_i - ubar_i)`. -/
@[simp]
theorem xf3CCPlusLO_one :
    xf3CCPlusLO 1 up down f x Q2 =
      2 * x * ∑ i, (f (quark (down i)) x Q2 - f (antiquark (up i)) x Q2) := by
  rw [xf3CCPlusLO_eq_of_sum_norm_sq_eq_one up down f x Q2 Matrix.sum_norm_sq_one_row_eq_one
    Matrix.sum_norm_sq_one_col_eq_one, Finset.sum_sub_distrib]

end NoMixing

variable (V)

/-!
## Quark/antiquark separation
-/

/-- **`F₂ + x F₃` sees only the quarks.** For `W⁻` absorption,
`F₂^{W⁻} + x F₃^{W⁻} = 4 x Σᵢ (Σⱼ ‖V i j‖²) u_i`. -/
theorem f2CCMinusLO_add_xf3CCMinusLO :
    f2CCMinusLO V up down f x Q2 + xf3CCMinusLO V up down f x Q2 =
      4 * x * ∑ i, (∑ j, ‖V i j‖ ^ 2) * f (quark (up i)) x Q2 := by
  rw [f2CCMinusLO_eq_sum_add_sum, xf3CCMinusLO_eq_sum_sub_sum]
  ring

/-- **`F₂ - x F₃` sees only the antiquarks.** For `W⁻` absorption,
`F₂^{W⁻} - x F₃^{W⁻} = 4 x Σⱼ (Σᵢ ‖V i j‖²) dbar_j`. -/
theorem f2CCMinusLO_sub_xf3CCMinusLO :
    f2CCMinusLO V up down f x Q2 - xf3CCMinusLO V up down f x Q2 =
      4 * x * ∑ j, (∑ i, ‖V i j‖ ^ 2) * f (antiquark (down j)) x Q2 := by
  rw [f2CCMinusLO_eq_sum_add_sum, xf3CCMinusLO_eq_sum_sub_sum]
  ring

/-- **`F₂ + x F₃` sees only the quarks.** For `W⁺` absorption,
`F₂^{W⁺} + x F₃^{W⁺} = 4 x Σⱼ (Σᵢ ‖V i j‖²) d_j`. -/
theorem f2CCPlusLO_add_xf3CCPlusLO : f2CCPlusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2 =
    4 * x * ∑ j, (∑ i, ‖V i j‖ ^ 2) * f (quark (down j)) x Q2 := by
  rw [f2CCPlusLO_eq_sum_add_sum, xf3CCPlusLO_eq_sum_sub_sum]
  ring

/-- **`F₂ - x F₃` sees only the antiquarks.** For `W⁺` absorption,
`F₂^{W⁺} - x F₃^{W⁺} = 4 x Σᵢ (Σⱼ ‖V i j‖²) ubar_i`. -/
theorem f2CCPlusLO_sub_xf3CCPlusLO : f2CCPlusLO V up down f x Q2 - xf3CCPlusLO V up down f x Q2 =
    4 * x * ∑ i, (∑ j, ‖V i j‖ ^ 2) * f (antiquark (up i)) x Q2 := by
  rw [f2CCPlusLO_eq_sum_add_sum, xf3CCPlusLO_eq_sum_sub_sum]
  ring

variable {V}

/-- With unit-norm rows of the mixing matrix, `F₂^{W⁻} + x F₃^{W⁻} = 4 x Σᵢ u_i`. The columns are
unconstrained, so this covers a rectangular `V`. -/
theorem f2CCMinusLO_add_xf3CCMinusLO_eq_of_row_sum_norm_sq_eq_one
    (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) :
    f2CCMinusLO V up down f x Q2 + xf3CCMinusLO V up down f x Q2 =
      4 * x * ∑ i, f (quark (up i)) x Q2 := by
  simp [f2CCMinusLO_add_xf3CCMinusLO, hrow]

/-- With unit-norm columns of the mixing matrix, `F₂^{W⁻} - x F₃^{W⁻} = 4 x Σⱼ dbar_j`. -/
theorem f2CCMinusLO_sub_xf3CCMinusLO_eq_of_col_sum_norm_sq_eq_one
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) :
    f2CCMinusLO V up down f x Q2 - xf3CCMinusLO V up down f x Q2 =
      4 * x * ∑ j, f (antiquark (down j)) x Q2 := by
  simp [f2CCMinusLO_sub_xf3CCMinusLO, hcol]

/-- With unit-norm columns of the mixing matrix, `F₂^{W⁺} + x F₃^{W⁺} = 4 x Σⱼ d_j`. -/
theorem f2CCPlusLO_add_xf3CCPlusLO_eq_of_col_sum_norm_sq_eq_one
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) :
    f2CCPlusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2 =
      4 * x * ∑ j, f (quark (down j)) x Q2 := by
  simp [f2CCPlusLO_add_xf3CCPlusLO, hcol]

/-- With unit-norm rows of the mixing matrix, `F₂^{W⁺} - x F₃^{W⁺} = 4 x Σᵢ ubar_i`. The columns
are unconstrained, so this covers a rectangular `V`. -/
theorem f2CCPlusLO_sub_xf3CCPlusLO_eq_of_row_sum_norm_sq_eq_one
    (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1) :
    f2CCPlusLO V up down f x Q2 - xf3CCPlusLO V up down f x Q2 =
      4 * x * ∑ i, f (antiquark (up i)) x Q2 := by
  simp [f2CCPlusLO_sub_xf3CCPlusLO, hrow]

variable (V)

/-!
## Positivity
-/

variable {f x Q2}

/-- **`|x F₃^{W⁻}| ≤ F₂^{W⁻}`** for `0 ≤ x` and non-negative quark and antiquark densities in
the active channels, the up-type quarks and down-type antiquarks: the parity-odd structure function
cannot exceed the parity-even one, because `F₂ + x F₃` and `F₂ - x F₃` are both non-negative. -/
theorem abs_xf3CCMinusLO_le_f2CCMinusLO (hx : 0 ≤ x) (hq : ∀ i, 0 ≤ f (quark (up i)) x Q2)
    (hqbar : ∀ j, 0 ≤ f (antiquark (down j)) x Q2) :
    |xf3CCMinusLO V up down f x Q2| ≤ f2CCMinusLO V up down f x Q2 := by
  have hadd := f2CCMinusLO_add_xf3CCMinusLO V up down f x Q2
  have hsub := f2CCMinusLO_sub_xf3CCMinusLO V up down f x Q2
  have hquark : 0 ≤ 4 * x * ∑ i, (∑ j, ‖V i j‖ ^ 2) * f (quark (up i)) x Q2 :=
    mul_nonneg (by positivity) <| Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hq _)
  have hantiquark : 0 ≤ 4 * x * ∑ j, (∑ i, ‖V i j‖ ^ 2) * f (antiquark (down j)) x Q2 :=
    mul_nonneg (by positivity) <| Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hqbar _)
  rw [abs_le]
  constructor <;> linarith

/-- **`|x F₃^{W⁺}| ≤ F₂^{W⁺}`** for `0 ≤ x` and non-negative quark and antiquark densities in
the active channels, the down-type quarks and up-type antiquarks. -/
theorem abs_xf3CCPlusLO_le_f2CCPlusLO (hx : 0 ≤ x) (hq : ∀ j, 0 ≤ f (quark (down j)) x Q2)
    (hqbar : ∀ i, 0 ≤ f (antiquark (up i)) x Q2) :
    |xf3CCPlusLO V up down f x Q2| ≤ f2CCPlusLO V up down f x Q2 := by
  rw [xf3CCPlusLO_eq_neg_xf3CCMinusLO_chargeConj, abs_neg, f2CCPlusLO_eq_f2CCMinusLO_chargeConj]
  exact abs_xf3CCMinusLO_le_f2CCMinusLO V up down hx (by simpa using hqbar) (by simpa using hq)

/-- `F₂^{W⁻}` is non-negative for `0 ≤ x` and non-negative up-type quark and down-type antiquark
densities. -/
theorem f2CCMinusLO_nonneg (hx : 0 ≤ x) (hq : ∀ i, 0 ≤ f (quark (up i)) x Q2)
    (hqbar : ∀ j, 0 ≤ f (antiquark (down j)) x Q2) : 0 ≤ f2CCMinusLO V up down f x Q2 :=
  (abs_nonneg _).trans (abs_xf3CCMinusLO_le_f2CCMinusLO V up down hx hq hqbar)

/-- `F₂^{W⁺}` is non-negative for `0 ≤ x` and non-negative down-type quark and up-type antiquark
densities. -/
theorem f2CCPlusLO_nonneg (hx : 0 ≤ x) (hq : ∀ j, 0 ≤ f (quark (down j)) x Q2)
    (hqbar : ∀ i, 0 ≤ f (antiquark (up i)) x Q2) : 0 ≤ f2CCPlusLO V up down f x Q2 :=
  (abs_nonneg _).trans (abs_xf3CCPlusLO_le_f2CCPlusLO V up down hx hq hqbar)

/-!
## The sum-rule integrands
-/

variable (f x Q2)

/-- **The Adler integrand for an arbitrary mixing matrix.**
`F₂^{W⁻} - F₂^{W⁺} = 2 x (Σᵢ (Σⱼ ‖V i j‖²) (u_i - ubar_i) - Σⱼ (Σᵢ ‖V i j‖²) (d_j - dbar_j))`:
each up-type valence density is weighted by the squared norm of its row of `V`, and each
down-type one by the squared norm of its column. -/
theorem f2CCMinusLO_sub_f2CCPlusLO :
    f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2 =
      2 * x * (∑ i, (∑ j, ‖V i j‖ ^ 2) * (f (quark (up i)) x Q2 - f (antiquark (up i)) x Q2) -
        ∑ j, (∑ i, ‖V i j‖ ^ 2) * (f (quark (down j)) x Q2 - f (antiquark (down j)) x Q2)) := by
  simp only [f2CCMinusLO_eq_sum_add_sum, f2CCPlusLO_eq_sum_add_sum, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- **The valence sum `x F₃^{W⁻} + x F₃^{W⁺}` for an arbitrary mixing matrix.**
`x F₃^{W⁻} + x F₃^{W⁺} = 2 x (Σᵢ (Σⱼ ‖V i j‖²) (u_i - ubar_i) + Σⱼ (Σᵢ ‖V i j‖²) (d_j - dbar_j))`,
with the same row and column weights as in `f2CCMinusLO_sub_f2CCPlusLO`. -/
theorem xf3CCMinusLO_add_xf3CCPlusLO :
    xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2 =
      2 * x * (∑ i, (∑ j, ‖V i j‖ ^ 2) * (f (quark (up i)) x Q2 - f (antiquark (up i)) x Q2) +
        ∑ j, (∑ i, ‖V i j‖ ^ 2) * (f (quark (down j)) x Q2 - f (antiquark (down j)) x Q2)) := by
  simp only [xf3CCMinusLO_eq_sum_sub_sum, xf3CCPlusLO_eq_sum_sub_sum, mul_sub,
    Finset.sum_sub_distrib]
  ring

variable {V}

/-- **The Adler integrand.** With unit-norm rows and columns of the mixing matrix,
`F₂^{W⁻} - F₂^{W⁺} = 2 x (Σᵢ (u_i - ubar_i) - Σⱼ (d_j - dbar_j))`: a difference of valence
densities, whose `dx / x` integral is fixed by the valence content of the target. For a proton,
`F₂^{W⁻} - F₂^{W⁺} = F₂^{νbar p} - F₂^{ν p}`. -/
theorem f2CCMinusLO_sub_f2CCPlusLO_eq_of_sum_norm_sq_eq_one (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) :
    f2CCMinusLO V up down f x Q2 - f2CCPlusLO V up down f x Q2 =
      2 * x * (∑ i, (f (quark (up i)) x Q2 - f (antiquark (up i)) x Q2) -
        ∑ j, (f (quark (down j)) x Q2 - f (antiquark (down j)) x Q2)) := by
  simp [f2CCMinusLO_sub_f2CCPlusLO, hrow, hcol]

/-- **The valence sum `x F₃^{W⁻} + x F₃^{W⁺}`.** With unit-norm rows and columns of the mixing
matrix, `x F₃^{W⁻} + x F₃^{W⁺} = 2 x (Σᵢ (u_i - ubar_i) + Σⱼ (d_j - dbar_j))`, the sum of the
valence densities of all the active flavours. For a proton this is
`x F₃^{νbar p} + x F₃^{ν p}`. -/
theorem xf3CCMinusLO_add_xf3CCPlusLO_eq_of_sum_norm_sq_eq_one (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) :
    xf3CCMinusLO V up down f x Q2 + xf3CCPlusLO V up down f x Q2 =
      2 * x * (∑ i, (f (quark (up i)) x Q2 - f (antiquark (up i)) x Q2) +
        ∑ j, (f (quark (down j)) x Q2 - f (antiquark (down j)) x Q2)) := by
  simp [xf3CCMinusLO_add_xf3CCPlusLO, hrow, hcol]

/-!
## The flavour-blind limit
-/

variable (V) in
/-- **`F₂^{W⁻} + F₂^{W⁺}` for an arbitrary mixing matrix.** Each up-type flavour enters through
`u_i + ubar_i`, weighted by the squared norm of its row of `V`, and each down-type flavour through
`d_j + dbar_j`, weighted by the squared norm of its column. -/
theorem f2CCMinusLO_add_f2CCPlusLO :
    f2CCMinusLO V up down f x Q2 + f2CCPlusLO V up down f x Q2 =
      2 * x * (∑ i, (∑ j, ‖V i j‖ ^ 2) * (f (quark (up i)) x Q2 + f (antiquark (up i)) x Q2) +
        ∑ j, (∑ i, ‖V i j‖ ^ 2) * (f (quark (down j)) x Q2 + f (antiquark (down j)) x Q2)) := by
  simp only [f2CCMinusLO_eq_sum_add_sum, f2CCPlusLO_eq_sum_add_sum, mul_add,
    Finset.sum_add_distrib]
  ring

/-- **Charged and neutral currents agree in the flavour-blind limit.** If the up-type and
down-type flavours together are all the flavours, each exactly once, and the rows and columns of
the mixing matrix have unit norm, then the average of `F₂^{W⁻}` and `F₂^{W⁺}` is the
neutral-current `F₂ = x Σ_f e_f² (q_f + qbar_f)` with every charge `e_f = 1`. -/
theorem f2CCMinusLO_add_f2CCPlusLO_eq_two_mul_f2LO [Fintype Flavor]
    (hbij : Function.Bijective (Sum.elim up down)) (hrow : ∀ i, ∑ j, ‖V i j‖ ^ 2 = 1)
    (hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1) :
    f2CCMinusLO V up down f x Q2 + f2CCPlusLO V up down f x Q2 =
      2 * f2LO (fun _ => 1) (fun a x Q2 => f (quark a) x Q2 + f (antiquark a) x Q2) x Q2 := by
  have hsum := (Equiv.ofBijective _ hbij).sum_comp
    (fun a => f (quark a) x Q2 + f (antiquark a) x Q2)
  simp only [Fintype.sum_sum_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr] at hsum
  rw [f2CCMinusLO_add_f2CCPlusLO, f2LO_def]
  simp only [hrow, hcol, one_pow, one_mul]
  rw [← hsum]
  ring

/-!
## Relabelling flavours

Relabelling the flavours of the target along a map `σ` relabels the active flavours of the
current. The isospin lemmas below are the case of `σ` a transposition of two flavours.
-/

section Relabel

variable {Flavor' : Type} (σ : Flavor' → Flavor) (up' : ι → Flavor') (down' : κ → Flavor')

/-- **`F₂^{W⁻}` of a relabelled target.** For the target whose species `s` carries the density
of `s.map σ`, `F₂^{W⁻}` with the active flavours `up'`, `down'` is `F₂^{W⁻}` of the target with
the active flavours `σ ∘ up'`, `σ ∘ down'`. -/
@[simp]
theorem f2CCMinusLO_comap_map :
    f2CCMinusLO V up' down' (comap (Species.map σ) f) x Q2 =
      f2CCMinusLO V (σ ∘ up') (σ ∘ down') f x Q2 := by
  simp only [f2CCMinusLO_def, comap_apply, Species.map_quark, Species.map_antiquark,
    Function.comp_apply]

/-- **`x F₃^{W⁻}` of a relabelled target.** For the target whose species `s` carries the density
of `s.map σ`, `x F₃^{W⁻}` with the active flavours `up'`, `down'` is `x F₃^{W⁻}` of the target
with the active flavours `σ ∘ up'`, `σ ∘ down'`. -/
@[simp]
theorem xf3CCMinusLO_comap_map :
    xf3CCMinusLO V up' down' (comap (Species.map σ) f) x Q2 =
      xf3CCMinusLO V (σ ∘ up') (σ ∘ down') f x Q2 := by
  simp only [xf3CCMinusLO_def, comap_apply, Species.map_quark, Species.map_antiquark,
    Function.comp_apply]

/-- **`F₂^{W⁺}` of a relabelled target.** For the target whose species `s` carries the density
of `s.map σ`, `F₂^{W⁺}` with the active flavours `up'`, `down'` is `F₂^{W⁺}` of the target with
the active flavours `σ ∘ up'`, `σ ∘ down'`. -/
@[simp]
theorem f2CCPlusLO_comap_map :
    f2CCPlusLO V up' down' (comap (Species.map σ) f) x Q2 =
      f2CCPlusLO V (σ ∘ up') (σ ∘ down') f x Q2 := by
  simp only [f2CCPlusLO_def, comap_apply, Species.map_quark, Species.map_antiquark,
    Function.comp_apply]

/-- **`x F₃^{W⁺}` of a relabelled target.** For the target whose species `s` carries the density
of `s.map σ`, `x F₃^{W⁺}` with the active flavours `up'`, `down'` is `x F₃^{W⁺}` of the target
with the active flavours `σ ∘ up'`, `σ ∘ down'`. -/
@[simp]
theorem xf3CCPlusLO_comap_map :
    xf3CCPlusLO V up' down' (comap (Species.map σ) f) x Q2 =
      xf3CCPlusLO V (σ ∘ up') (σ ∘ down') f x Q2 := by
  simp only [xf3CCPlusLO_def, comap_apply, Species.map_quark, Species.map_antiquark,
    Function.comp_apply]

end Relabel

/-!
## Isospin: the neutron seen by a one-generation current

For a charged current joining a single up-type flavour `u` to a single down-type flavour `d`,
exchanging `u` and `d` in the target exchanges the roles of `W⁻` and `W⁺`: the `W⁺` structure
functions of the isospin partner `PDF.speciesSwapFlavor u d f` are the `W⁻` structure functions of
`f`, and conversely. Under exact isospin symmetry the neutron is the isospin partner of the proton,
so `F^{ν n} = F^{νbar p}` and `F^{νbar n} = F^{ν p}` for this current.
-/

section Isospin

variable [DecidableEq Flavor] (u d : Flavor)

/-- **`F₂^{W⁺}` of the isospin partner.** For a current joining `u` to `d`, `F₂^{W⁺}` of the
target with `u` and `d` exchanged is `F₂^{W⁻}` of the target: `F₂^{ν n} = F₂^{νbar p}`. -/
@[simp]
theorem f2CCPlusLO_speciesSwapFlavor :
    f2CCPlusLO V (fun _ => u) (fun _ => d) (speciesSwapFlavor u d f) x Q2 =
      f2CCMinusLO V (fun _ => u) (fun _ => d) f x Q2 := by
  rw [speciesSwapFlavor_eq_comap, f2CCPlusLO_comap_map, f2CCPlusLO_def, f2CCMinusLO_def]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]

/-- **`x F₃^{W⁺}` of the isospin partner.** For a current joining `u` to `d`, `x F₃^{W⁺}` of the
target with `u` and `d` exchanged is `x F₃^{W⁻}` of the target: `x F₃^{ν n} = x F₃^{νbar p}`. -/
@[simp]
theorem xf3CCPlusLO_speciesSwapFlavor :
    xf3CCPlusLO V (fun _ => u) (fun _ => d) (speciesSwapFlavor u d f) x Q2 =
      xf3CCMinusLO V (fun _ => u) (fun _ => d) f x Q2 := by
  rw [speciesSwapFlavor_eq_comap, xf3CCPlusLO_comap_map, xf3CCPlusLO_def, xf3CCMinusLO_def]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- **`F₂^{W⁻}` of the isospin partner.** For a current joining `u` to `d`, `F₂^{W⁻}` of the
target with `u` and `d` exchanged is `F₂^{W⁺}` of the target: `F₂^{νbar n} = F₂^{ν p}`. -/
@[simp]
theorem f2CCMinusLO_speciesSwapFlavor :
    f2CCMinusLO V (fun _ => u) (fun _ => d) (speciesSwapFlavor u d f) x Q2 =
      f2CCPlusLO V (fun _ => u) (fun _ => d) f x Q2 := by
  rw [speciesSwapFlavor_eq_comap, f2CCMinusLO_comap_map, f2CCPlusLO_def, f2CCMinusLO_def]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]

/-- **`x F₃^{W⁻}` of the isospin partner.** For a current joining `u` to `d`, `x F₃^{W⁻}` of the
target with `u` and `d` exchanged is `x F₃^{W⁺}` of the target: `x F₃^{νbar n} = x F₃^{ν p}`. -/
@[simp]
theorem xf3CCMinusLO_speciesSwapFlavor :
    xf3CCMinusLO V (fun _ => u) (fun _ => d) (speciesSwapFlavor u d f) x Q2 =
      xf3CCPlusLO V (fun _ => u) (fun _ => d) f x Q2 := by
  rw [speciesSwapFlavor_eq_comap, xf3CCMinusLO_comap_map, xf3CCPlusLO_def, xf3CCMinusLO_def]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

end Isospin

/-!
## The species that absorb a `W`
-/

section AbsorbingSpecies

omit [Fintype ι] [Fintype κ]

/-- The parton species that absorb a `W⁻`, the species whose densities enter `f2CCMinusLO` and
`xf3CCMinusLO`: the up-type quarks and the down-type antiquarks. -/
def wMinusSpecies (up : ι → Flavor) (down : κ → Flavor) : Set (Species Flavor) :=
  Set.range (fun i => quark (up i)) ∪ Set.range (fun j => antiquark (down j))

/-- The parton species that absorb a `W⁺`, the species whose densities enter `f2CCPlusLO` and
`xf3CCPlusLO`: the down-type quarks and the up-type antiquarks. -/
def wPlusSpecies (up : ι → Flavor) (down : κ → Flavor) : Set (Species Flavor) :=
  Set.range (fun j => quark (down j)) ∪ Set.range (fun i => antiquark (up i))

/-- A species absorbs a `W⁻` exactly when it is an up-type quark or a down-type antiquark. -/
theorem mem_wMinusSpecies_iff (s : Species Flavor) :
    s ∈ wMinusSpecies up down ↔ (∃ i, quark (up i) = s) ∨ ∃ j, antiquark (down j) = s :=
  Iff.rfl

/-- A species absorbs a `W⁺` exactly when it is a down-type quark or an up-type antiquark. -/
theorem mem_wPlusSpecies_iff (s : Species Flavor) :
    s ∈ wPlusSpecies up down ↔ (∃ j, quark (down j) = s) ∨ ∃ i, antiquark (up i) = s :=
  Iff.rfl

/-- A quark absorbs a `W⁻` exactly when its flavour is up-type. -/
@[simp]
theorem quark_mem_wMinusSpecies_iff (a : Flavor) :
    quark a ∈ wMinusSpecies up down ↔ a ∈ Set.range up := by
  simp [mem_wMinusSpecies_iff]

/-- An antiquark absorbs a `W⁻` exactly when its flavour is down-type. -/
@[simp]
theorem antiquark_mem_wMinusSpecies_iff (a : Flavor) :
    antiquark a ∈ wMinusSpecies up down ↔ a ∈ Set.range down := by
  simp [mem_wMinusSpecies_iff]

/-- The gluon does not absorb a `W⁻`. -/
@[simp]
theorem gluon_notMem_wMinusSpecies : Species.gluon ∉ wMinusSpecies up down := by
  simp [mem_wMinusSpecies_iff]

/-- A quark absorbs a `W⁺` exactly when its flavour is down-type. -/
@[simp]
theorem quark_mem_wPlusSpecies_iff (a : Flavor) :
    quark a ∈ wPlusSpecies up down ↔ a ∈ Set.range down := by
  simp [mem_wPlusSpecies_iff]

/-- An antiquark absorbs a `W⁺` exactly when its flavour is up-type. -/
@[simp]
theorem antiquark_mem_wPlusSpecies_iff (a : Flavor) :
    antiquark a ∈ wPlusSpecies up down ↔ a ∈ Set.range up := by
  simp [mem_wPlusSpecies_iff]

/-- The gluon does not absorb a `W⁺`. -/
@[simp]
theorem gluon_notMem_wPlusSpecies : Species.gluon ∉ wPlusSpecies up down := by
  simp [mem_wPlusSpecies_iff]

/-- The charge conjugate of a species absorbs a `W⁻` exactly when the species absorbs a `W⁺`. -/
@[simp]
theorem conj_mem_wMinusSpecies_iff (s : Species Flavor) :
    s.conj ∈ wMinusSpecies up down ↔ s ∈ wPlusSpecies up down := by
  cases s <;> simp [Species.conj_quark, Species.conj_antiquark, Species.conj_gluon]

/-- The charge conjugate of a species absorbs a `W⁺` exactly when the species absorbs a `W⁻`. -/
@[simp]
theorem conj_mem_wPlusSpecies_iff (s : Species Flavor) :
    s.conj ∈ wPlusSpecies up down ↔ s ∈ wMinusSpecies up down := by
  rw [← conj_mem_wMinusSpecies_iff, Species.conj_conj]

/-- **The two charged-current channels select disjoint species** exactly when no flavour is both
up-type and down-type. -/
theorem disjoint_wMinusSpecies_wPlusSpecies_iff :
    Disjoint (wMinusSpecies up down) (wPlusSpecies up down) ↔ ∀ i j, up i ≠ down j := by
  grind [wMinusSpecies, wPlusSpecies, Set.disjoint_union_left, Set.disjoint_union_right,
    Set.disjoint_range_iff]

end AbsorbingSpecies

/-!
## Dependence on the mixing matrix and on the parton densities
-/

section Dependence

variable {up down f x Q2}

/-- `F₂^{W⁻}` depends on the mixing matrix only through the moduli of its entries. -/
theorem f2CCMinusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    f2CCMinusLO V up down f x Q2 = f2CCMinusLO W up down f x Q2 := by
  simp only [f2CCMinusLO_def, hVW]

/-- `x F₃^{W⁻}` depends on the mixing matrix only through the moduli of its entries. -/
theorem xf3CCMinusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    xf3CCMinusLO V up down f x Q2 = xf3CCMinusLO W up down f x Q2 := by
  simp only [xf3CCMinusLO_def, hVW]

/-- `F₂^{W⁺}` depends on the mixing matrix only through the moduli of its entries. -/
theorem f2CCPlusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    f2CCPlusLO V up down f x Q2 = f2CCPlusLO W up down f x Q2 := by
  simp only [f2CCPlusLO_def, hVW]

/-- `x F₃^{W⁺}` depends on the mixing matrix only through the moduli of its entries. -/
theorem xf3CCPlusLO_eq_of_norm_eq {W : Matrix ι κ ℂ} (hVW : ∀ i j, ‖V i j‖ = ‖W i j‖) :
    xf3CCPlusLO V up down f x Q2 = xf3CCPlusLO W up down f x Q2 := by
  simp only [xf3CCPlusLO_def, hVW]

omit [Fintype ι] [Fintype κ] in
/-- Two densities that agree on the species absorbing a `W⁻` agree on every up-type quark and
every down-type antiquark. -/
theorem eq_and_eq_of_eqOn_wMinusSpecies {f f' : Pdf (Species Flavor)}
    (h : ∀ s ∈ wMinusSpecies up down, f s = f' s) :
    (∀ i, f (quark (up i)) = f' (quark (up i))) ∧
      ∀ j, f (antiquark (down j)) = f' (antiquark (down j)) :=
  ⟨fun i => h _ (Or.inl ⟨i, rfl⟩), fun j => h _ (Or.inr ⟨j, rfl⟩)⟩

omit [Fintype ι] [Fintype κ] in
/-- Two densities that agree on the species absorbing a `W⁺` agree on every down-type quark and
every up-type antiquark. -/
theorem eq_and_eq_of_eqOn_wPlusSpecies {f f' : Pdf (Species Flavor)}
    (h : ∀ s ∈ wPlusSpecies up down, f s = f' s) :
    (∀ j, f (quark (down j)) = f' (quark (down j))) ∧
      ∀ i, f (antiquark (up i)) = f' (antiquark (up i)) :=
  ⟨fun j => h _ (Or.inl ⟨j, rfl⟩), fun i => h _ (Or.inr ⟨i, rfl⟩)⟩

variable (V up down x Q2)

/-- **Flavour selection for `F₂^{W⁻}`.** It depends on the parton densities only through those of
the species that absorb a `W⁻`. -/
theorem dependsOn_f2CCMinusLO :
    DependsOn (fun f : Pdf (Species Flavor) => f2CCMinusLO V up down f x Q2)
      (wMinusSpecies up down) := by
  intro f f' hff'
  obtain ⟨hq, ha⟩ := eq_and_eq_of_eqOn_wMinusSpecies hff'
  simp only [f2CCMinusLO_def, hq, ha]

/-- **Flavour selection for `x F₃^{W⁻}`.** It depends on the parton densities only through those
of the species that absorb a `W⁻`. -/
theorem dependsOn_xf3CCMinusLO :
    DependsOn (fun f : Pdf (Species Flavor) => xf3CCMinusLO V up down f x Q2)
      (wMinusSpecies up down) := by
  intro f f' hff'
  obtain ⟨hq, ha⟩ := eq_and_eq_of_eqOn_wMinusSpecies hff'
  simp only [xf3CCMinusLO_def, hq, ha]

/-- **Flavour selection for `F₂^{W⁺}`.** It depends on the parton densities only through those of
the species that absorb a `W⁺`. -/
theorem dependsOn_f2CCPlusLO :
    DependsOn (fun f : Pdf (Species Flavor) => f2CCPlusLO V up down f x Q2)
      (wPlusSpecies up down) := by
  intro f f' hff'
  obtain ⟨hq, ha⟩ := eq_and_eq_of_eqOn_wPlusSpecies hff'
  simp only [f2CCPlusLO_def, hq, ha]

/-- **Flavour selection for `x F₃^{W⁺}`.** It depends on the parton densities only through those
of the species that absorb a `W⁺`. -/
theorem dependsOn_xf3CCPlusLO :
    DependsOn (fun f : Pdf (Species Flavor) => xf3CCPlusLO V up down f x Q2)
      (wPlusSpecies up down) := by
  intro f f' hff'
  obtain ⟨hq, ha⟩ := eq_and_eq_of_eqOn_wPlusSpecies hff'
  simp only [xf3CCPlusLO_def, hq, ha]

end Dependence

end DIS
end Scattering
end QFT
end EpsilonEridani
