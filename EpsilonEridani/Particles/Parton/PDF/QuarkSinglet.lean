/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.PDF.ChargeConjugation
public import EpsilonEridani.Particles.Parton.SingletDecomposition
public import Mathlib.Algebra.BigOperators.Balance

/-!
# Quark singlet and charge-even non-singlet parton densities

At fixed momentum fraction and scale, the quark singlet sums the quark plus antiquark density
over flavours. The charge-even non-singlet density subtracts the flavour average from each
quark plus antiquark density. Its flavour sum vanishes, and adding the average recovers the
original flavour density.

For helicity distributions these are the density `ΔΣ` and the combinations `Δq_NS`.
The singlet is defined using `Species.singlet`, and the non-singlet uses Mathlib's
`Fintype.balance` on `PDF.quarkAddAntiquark`. Both definitions also apply to unpolarized densities.
A Mellin moment of the singlet is the sum of the quark and antiquark moments, provided the moment
integrands are integrable. For helicity distributions, the zeroth Mellin moment is the sum of the
flavour helicity charges.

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

/-- The singlet projection of the species densities at fixed momentum fraction and scale. -/
theorem quarkSinglet_def (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    quarkSinglet f x Q2 = Species.singlet (fun s => f s x Q2) :=
  (rfl)

/-- The quark singlet is the flavour sum of the charge-even density. -/
theorem quarkSinglet_apply (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    quarkSinglet f x Q2 = ∑ i, quarkAddAntiquark f i x Q2 := by
  simp only [quarkSinglet_def, Species.singlet_apply, quarkAddAntiquark_apply]

/-- Charge conjugation preserves the quark singlet. -/
@[simp]
theorem quarkSinglet_chargeConj (f : Pdf (Species Flavor)) :
    quarkSinglet (chargeConj f) = quarkSinglet f := by
  funext x Q2
  simp only [quarkSinglet_apply, quarkAddAntiquark_chargeConj]

/-- The charge-even non-singlet density of each flavour is its quark plus antiquark density
minus the average quark plus antiquark density over all flavours. -/
def quarkNonSinglet (f : Pdf (Species Flavor)) : Pdf Flavor :=
  fun i x Q2 => Fintype.balance (fun j => quarkAddAntiquark f j x Q2) i

/-- Subtracting the singlet per flavour extracts the charge-even non-singlet density. -/
theorem quarkNonSinglet_apply (f : Pdf (Species Flavor)) (i : Flavor) (x Q2 : ℝ) :
    quarkNonSinglet f i x Q2 =
      quarkAddAntiquark f i x Q2 - quarkSinglet f x Q2 / Fintype.card Flavor := by
  rw [quarkNonSinglet, Fintype.balance_apply, Fintype.expect_eq_sum_div_card, quarkSinglet_apply]

/-- Charge conjugation preserves each charge-even non-singlet density. -/
@[simp]
theorem quarkNonSinglet_chargeConj (f : Pdf (Species Flavor)) :
    quarkNonSinglet (chargeConj f) = quarkNonSinglet f := by
  funext i x Q2
  simp only [quarkNonSinglet_apply, quarkAddAntiquark_chargeConj, quarkSinglet_chargeConj]

/-- The non-singlet densities have zero flavour sum. -/
@[simp]
theorem sum_quarkNonSinglet (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    ∑ i, quarkNonSinglet f i x Q2 = 0 :=
  Fintype.sum_balance _

/-- Adding the singlet contribution recovers the charge-even density of a flavour. -/
@[simp]
theorem quarkNonSinglet_add_quarkSinglet_div_card
    (f : Pdf (Species Flavor)) (i : Flavor) (x Q2 : ℝ) :
    quarkNonSinglet f i x Q2 + quarkSinglet f x Q2 / Fintype.card Flavor =
      quarkAddAntiquark f i x Q2 := by
  rw [quarkNonSinglet_apply, sub_add_cancel]

/-- A weighted flavour sum splits into the singlet weighted by the mean weight and the
weighted sum of the non-singlet densities. -/
theorem sum_mul_quarkAddAntiquark (w : Flavor → ℝ) (f : Pdf (Species Flavor)) (x Q2 : ℝ) :
    ∑ i, w i * quarkAddAntiquark f i x Q2 =
      (∑ i, w i) / Fintype.card Flavor * quarkSinglet f x Q2 +
        ∑ i, w i * quarkNonSinglet f i x Q2 := by
  simp_rw [← quarkNonSinglet_add_quarkSinglet_div_card, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

/-- The Mellin moment of the quark singlet is the sum of the quark and antiquark moments
when their moment integrands are integrable on the unit interval. -/
theorem integral_pow_mul_quarkSinglet_eq_sum_mellinMoment
    {f : Pdf (Species Flavor)} {n : ℕ} {Q2 : ℝ}
    (hq : ∀ i, IntegrableOn (fun x => x ^ n * f (.quark i) x Q2) (Set.Icc 0 1))
    (hqbar : ∀ i, IntegrableOn (fun x => x ^ n * f (.antiquark i) x Q2) (Set.Icc 0 1)) :
    ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * quarkSinglet f x Q2 =
      ∑ i, (mellinMoment f n (.quark i) Q2 + mellinMoment f n (.antiquark i) Q2) := by
  calc
    _ = ∑ i, mellinMoment (quarkAddAntiquark f) n i Q2 := by
      simp only [quarkSinglet_apply, Finset.mul_sum, mellinMoment]
      refine integral_finsetSum _ (fun i _ => ?_)
      simpa only [quarkAddAntiquark_apply, mul_add] using ((hq i).fun_add (hqbar i)).integrable
    _ = _ := Finset.sum_congr rfl fun i _ =>
      mellinMoment_quarkAddAntiquark
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 (hq i))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 (hqbar i))

/-- The first moment of a helicity singlet is the sum of the quark helicity charges. -/
theorem integral_quarkSinglet_eq_sum_helicityCharge {f : Pdf (Species Flavor)} {Q2 : ℝ}
    (hq : ∀ i, IntegrableOn (fun x => f (.quark i) x Q2) (Set.Icc 0 1))
    (hqbar : ∀ i, IntegrableOn (fun x => f (.antiquark i) x Q2) (Set.Icc 0 1)) :
    ∫ x in Set.Icc (0 : ℝ) 1, quarkSinglet f x Q2 = ∑ i, helicityCharge f i Q2 := by
  simpa only [pow_zero, one_mul, helicityCharge_def] using
    integral_pow_mul_quarkSinglet_eq_sum_mellinMoment (n := 0)
      (by simpa only [pow_zero, one_mul] using hq)
      (by simpa only [pow_zero, one_mul] using hqbar)

end EpsilonEridani.Particles.Parton.PDF
