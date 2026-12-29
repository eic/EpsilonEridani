/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.Particles.Parton.SingletDecomposition
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Quark singlet and charge-even non-singlet parton densities

At fixed momentum fraction and scale, the quark singlet sums the quark plus antiquark density
over flavours. The charge-even non-singlet density subtracts the flavour average from each
quark plus antiquark density. Its flavour sum vanishes, and adding the average recovers the
original flavour density.

For helicity distributions these are the density `ΔΣ` and the combinations `Δq_NS`.
Integrating `ΔΣ` on the unit interval gives the sum of the flavour helicity charges.
The definitions use `Species.singlet` and `PDF.quarkAddAntiquark` and also apply to
unpolarized densities.

## References

* B. Lampe and E. Reya, *Spin physics and polarized structure functions*,
  Phys. Rept. **332** (2000) 1, §2 (arXiv:hep-ph/9810270).
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace EpsilonEridani.Particles.Parton.PDF

variable {Flavor : Type} [Fintype Flavor]

/-- The sum of quark and antiquark densities over flavours at each momentum fraction and scale. -/
def quarkSinglet (f : Pdf (Species Flavor)) (x Q2 : ℝ) : ℝ :=
  Species.singlet (fun s => f s x Q2)

/-- The quark singlet is the flavour sum of the charge-even density. -/
theorem quarkSinglet_apply (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    quarkSinglet f x Q2 = ∑ i, quarkAddAntiquark f i x Q2 := by
  simp only [quarkSinglet, Species.singlet_apply, quarkAddAntiquark_apply]

/-- The charge-even non-singlet density of each flavour is its quark plus antiquark density
minus the average quark plus antiquark density over all flavours. -/
def quarkNonSinglet (f : Pdf (Species Flavor)) : Pdf Flavor :=
  fun i x Q2 => quarkAddAntiquark f i x Q2 - 𝔼 j, quarkAddAntiquark f j x Q2

/-- Subtracting the singlet per flavour extracts the charge-even non-singlet density. -/
theorem quarkNonSinglet_apply (f : Pdf (Species Flavor)) (i : Flavor) (x Q2 : ℝ) :
    quarkNonSinglet f i x Q2 =
      quarkAddAntiquark f i x Q2 - quarkSinglet f x Q2 / Fintype.card Flavor := by
  rw [quarkNonSinglet, Fintype.expect_eq_sum_div_card, quarkSinglet_apply]

/-- The non-singlet densities have zero flavour sum. -/
@[simp]
theorem sum_quarkNonSinglet (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    ∑ i, quarkNonSinglet f i x Q2 = 0 := by
  simp only [quarkNonSinglet, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_mul_expect, sub_self]

/-- Adding the singlet contribution recovers the charge-even density of a flavour. -/
@[simp]
theorem quarkNonSinglet_add_quarkSinglet_div_card
    (f : Pdf (Species Flavor)) (i : Flavor) (x Q2 : ℝ) :
    quarkNonSinglet f i x Q2 + quarkSinglet f x Q2 / Fintype.card Flavor =
      quarkAddAntiquark f i x Q2 := by
  rw [quarkNonSinglet_apply, sub_add_cancel]

/-- The first moment of a helicity singlet is the sum of the quark helicity charges. -/
theorem integral_quarkSinglet_eq_sum_helicityCharge {f : Pdf (Species Flavor)} {Q2 : ℝ}
    (hq : ∀ i, IntegrableOn (fun x => f (.quark i) x Q2) (Set.Icc 0 1))
    (hqbar : ∀ i, IntegrableOn (fun x => f (.antiquark i) x Q2) (Set.Icc 0 1)) :
    ∫ x in Set.Icc (0 : ℝ) 1, quarkSinglet f x Q2 = ∑ i, helicityCharge f i Q2 := by
  simp only [quarkSinglet_apply, quarkAddAntiquark_apply,
    helicityCharge_eq_integral (hq _) (hqbar _)]
  exact integral_finsetSum _ (fun i _ => (hq i).add (hqbar i))

end EpsilonEridani.Particles.Parton.PDF
