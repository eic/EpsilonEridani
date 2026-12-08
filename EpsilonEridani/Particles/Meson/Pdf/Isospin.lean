/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Meson.Pdf.Basic

/-!
# Isospin and charge conjugation among the charged-pion densities

The parton densities of the pseudoscalar mesons are recorded as an assignment
`F : PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)` of a density to each meson, an
arbitrary assignment. Two symmetries constrain it, and they are stated as two separate
hypotheses.

* `IsChargeConjCovariant F`: the densities of the charge-conjugate meson are the charge conjugates
  of the meson's densities, `F M.chargeConj = PDF.chargeConj (F M)`. It expresses the
  charge-conjugation invariance of the strong interaction, and is not conditioned on the
  flavour-breaking data.
* `IsSwapFlavorCovariant LightFlavor.charge u d F`, isospin covariance: the densities of the
  isospin conjugate `M.swapFlavor LightFlavor.charge u d` (up and down exchanged in the valence
  content) are the meson's with up and down exchanged, `PDF.speciesSwapFlavor u d (F M)`. It is
  what the isospin limit provides, so the relations below follow from the two covariances. The
  flavour-breaking data `b : FlavorBreaking` enters through a family
  `F : FlavorBreaking → PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)` of
  assignments, one for each value of the breaking data, constrained by the conditional
  `b.IsIsospinLimit → IsSwapFlavorCovariant LightFlavor.charge u d (F b)`
  (`piPlus_quark_u_eq_antiquark_d_of_isIsospinLimit`), which asserts nothing away from the
  isospin limit, never an approximate equality.

From charge conjugation alone the negative pion's density of any species is the positive pion's
density of the conjugate species (`IsChargeConjCovariant.piMinus_apply`). Under both
covariances the two symmetries combine, since isospin conjugation sends `π⁺` to `π⁻` and charge
conjugation sends `π⁻` back to `π⁺`: the positive pion's densities are invariant under charge
conjugation composed with the exchange of up and down
(`IsSwapFlavorCovariant.piPlus_eq_chargeConj_speciesSwapFlavor`), an instance of the general
`IsSwapFlavorCovariant.eq_chargeConj_speciesSwapFlavor` for a meson whose flavour exchange is its
charge conjugate. Read species by species this gives `u^{π⁺} = dbar^{π⁺}`
(`piPlus_quark_u_eq_antiquark_d`), `d^{π⁺} = ubar^{π⁺}` and `s^{π⁺} = sbar^{π⁺}`, at every
momentum fraction and every scale. For the valence numbers it gives `n_d = -n_u` and `n_s = 0`,
so of the three valence sum rules of the positive pion only the up-quark one is independent
(`hasValenceNumbers_piPlus_iff`).

The equality `u^{π⁺} = dbar^{π⁺}` is necessary in the isospin limit but forces neither the
isospin limit nor isospin covariance (`exists_not_isIsospinLimit_piPlus_quark_u_eq_antiquark_d`):
there is a family of assignments indexed by the breaking data, each satisfying the density
assumptions and charge-conjugation covariance and isospin covariant in the isospin limit, whose
assignment at the breaking data of the PDG light-quark masses is not isospin covariant and still has
`u^{π⁺} = dbar^{π⁺}`. In the isospin limit the family is the valence model
`PseudoscalarMeson.valenceModelPdf` (`isChargeConjCovariant_valenceModelPdf`,
`isSwapFlavorCovariant_valenceModelPdf`); away from it, the valence model with each neutral meson
given the valence model of its isospin partner, which leaves the charged pions untouched.

The neutral pion, a superposition of `u ubar` and `d dbar`, has no single valence pair and is not a
`PseudoscalarMeson`, so the relation of its densities to those of the charged pions is not stated
here.

## Main results

* `IsChargeConjCovariant.piMinus_apply`: the negative pion's densities are the positive pion's at
  the conjugate species, with no isospin hypothesis.
* `IsSwapFlavorCovariant.piMinus_eq_speciesSwapFlavor_piPlus`: under isospin covariance alone, the
  negative pion's densities are the positive pion's with up and down exchanged.
* `IsSwapFlavorCovariant.piPlus_eq_chargeConj_speciesSwapFlavor`: under both covariances the
  positive pion's densities are invariant under charge conjugation composed with the exchange of
  up and down.
* `piPlus_quark_u_eq_antiquark_d`, `piPlus_quark_d_eq_antiquark_u`,
  `piPlus_quark_s_eq_antiquark_s`: the resulting equalities of the positive pion's densities.
* `piPlus_quark_u_eq_antiquark_d_of_isIsospinLimit`: for a family of assignments isospin covariant
  in the isospin limit, `u^{π⁺} = dbar^{π⁺}` at breaking data in the isospin limit.
* `pdfValenceNumber_piPlus_d_eq_neg_u`, `pdfValenceNumber_piPlus_eq_zero_of_ne`,
  `pdfValenceNumber_piPlus_s_eq_zero`: under both covariances the positive pion's down valence
  number is minus its up one, and its valence number of every other flavour, strange included,
  vanishes.
* `hasValenceNumbers_piPlus_iff`: under both covariances the valence numbers of the positive pion
  reduce to the up-quark sum rule.
* `exists_not_isIsospinLimit_piPlus_quark_u_eq_antiquark_d`: a family of assignments satisfying
  the assumptions, charge-conjugation covariant, and isospin covariant in the isospin limit, whose
  assignment at breaking data with non-zero isospin-breaking parameter is not isospin covariant and
  has `u^{π⁺} = dbar^{π⁺}`.

## References

* J. F. Owens, *Q²-dependent parametrizations of pion parton distribution functions*,
  Phys. Rev. D 30 (1984) 943: the isospin and charge-conjugation relations among the pion
  densities.
* M. Glück, E. Reya and A. Vogt, *Pionic parton distributions*, Z. Phys. C 53 (1992) 651.
* S. Navas et al. (Particle Data Group), *Review of Particle Physics*, Phys. Rev. D 110 (2024)
  030001: the light-quark masses, in the MS-bar scheme at `μ = 2 GeV`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open Parton Parton.LightFlavor

variable {F : PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)}

/-! ### The charged pions -/

/-- **Charge conjugation relates the two charged pions**: the density of any species in the
negative pion is the density of the conjugate species in the positive pion. No isospin
hypothesis is needed. -/
theorem IsChargeConjCovariant.piMinus_apply (hF : IsChargeConjCovariant F) (s : Species LightFlavor)
    (x Q2 : ℝ) : F piMinus s x Q2 = F piPlus s.conj x Q2 := by
  rw [piMinus_eq_chargeConj_piPlus, hF.chargeConj_apply]

/-- Under isospin covariance alone, the negative pion's densities are the positive pion's with up
and down exchanged. -/
theorem IsSwapFlavorCovariant.piMinus_eq_speciesSwapFlavor_piPlus
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) :
    F piMinus = PDF.speciesSwapFlavor u d (F piPlus) := by
  rw [← piPlus_swapFlavor_u_d_eq_piMinus, (isSwapFlavorCovariant_iff _ _ _).1 hI]

/-- **The positive pion under both covariances**: its densities are invariant under charge
conjugation composed with the exchange of up and down, since isospin conjugation sends `π⁺` to
`π⁻` and charge conjugation sends `π⁻` back to `π⁺`. -/
theorem IsSwapFlavorCovariant.piPlus_eq_chargeConj_speciesSwapFlavor
    (hC : IsChargeConjCovariant F) (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) :
    F piPlus = PDF.chargeConj (PDF.speciesSwapFlavor u d (F piPlus)) :=
  hI.eq_chargeConj_speciesSwapFlavor hC piPlus_swapFlavor_u_d_eq_chargeConj

/-- **The up-quark density of the positive pion is its down-antiquark density** under
charge-conjugation and isospin covariance, at every momentum fraction and every scale. -/
theorem piPlus_quark_u_eq_antiquark_d (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) :
    F piPlus (.quark u) = F piPlus (.antiquark d) := by
  rw [PDF.quark_eq_antiquark_swap_of_eq_chargeConj_speciesSwapFlavor
    (hI.piPlus_eq_chargeConj_speciesSwapFlavor hC), Equiv.swap_apply_left]

/-- The down-quark density of the positive pion is its up-antiquark density under
charge-conjugation and isospin covariance. -/
theorem piPlus_quark_d_eq_antiquark_u (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) :
    F piPlus (.quark d) = F piPlus (.antiquark u) := by
  rw [PDF.quark_eq_antiquark_swap_of_eq_chargeConj_speciesSwapFlavor
    (hI.piPlus_eq_chargeConj_speciesSwapFlavor hC), Equiv.swap_apply_right]

/-- The strange-quark density of the positive pion is its strange-antiquark density under
charge-conjugation and isospin covariance. -/
theorem piPlus_quark_s_eq_antiquark_s (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) :
    F piPlus (.quark s) = F piPlus (.antiquark s) := by
  rw [PDF.quark_eq_antiquark_swap_of_eq_chargeConj_speciesSwapFlavor
    (hI.piPlus_eq_chargeConj_speciesSwapFlavor hC),
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]

/-- **In the isospin limit, the up-quark density of the positive pion is its down-antiquark
density**: the form of `piPlus_quark_u_eq_antiquark_d` for a family `F` of density assignments
indexed by the breaking data, whose assignment `F b` is isospin covariant if `b` is in the isospin
limit (an implication from the vanishing of the isospin-breaking parameter, asserting nothing away
from it) and charge-conjugation covariant. A family isospin covariant at every breaking data in
the isospin limit, as in `exists_not_isIsospinLimit_piPlus_quark_u_eq_antiquark_d`, supplies the
hypothesis at each `b`. -/
theorem piPlus_quark_u_eq_antiquark_d_of_isIsospinLimit
    {F : FlavorBreaking → PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)}
    {b : FlavorBreaking}
    (hI : b.IsIsospinLimit → IsSwapFlavorCovariant LightFlavor.charge u d (F b))
    (hC : IsChargeConjCovariant (F b)) (hb : b.IsIsospinLimit) :
    F b piPlus (.quark u) = F b piPlus (.antiquark d) :=
  piPlus_quark_u_eq_antiquark_d hC (hI hb)

/-- Under charge-conjugation and isospin covariance the positive pion carries as many net down
antiquarks as net up quarks: its down valence number is minus its up valence number, at every
scale. -/
theorem pdfValenceNumber_piPlus_d_eq_neg_u (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) (Q2 : ℝ) :
    PDF.valenceNumber (F piPlus) d Q2 = -PDF.valenceNumber (F piPlus) u Q2 := by
  rw [PDF.valenceNumber_eq_neg_swap_of_eq_chargeConj_speciesSwapFlavor
    (hI.piPlus_eq_chargeConj_speciesSwapFlavor hC),
    Equiv.swap_apply_right]

/-- Under charge-conjugation and isospin covariance the positive pion carries no net quarks of any
flavour other than up and down, at every scale. -/
theorem pdfValenceNumber_piPlus_eq_zero_of_ne (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) {k : LightFlavor} (hu : k ≠ u)
    (hd : k ≠ d) (Q2 : ℝ) : PDF.valenceNumber (F piPlus) k Q2 = 0 :=
  PDF.valenceNumber_eq_zero_of_eq_chargeConj_speciesSwapFlavor
    (hI.piPlus_eq_chargeConj_speciesSwapFlavor hC)
    (Equiv.swap_apply_of_ne_of_ne hu hd) Q2

/-- Under charge-conjugation and isospin covariance the positive pion carries no net strangeness,
at every scale. -/
theorem pdfValenceNumber_piPlus_s_eq_zero (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) (Q2 : ℝ) :
    PDF.valenceNumber (F piPlus) s Q2 = 0 :=
  pdfValenceNumber_piPlus_eq_zero_of_ne hC hI (by decide) (by decide) Q2

/-- **Under charge-conjugation and isospin covariance the three valence sum rules of the positive
pion reduce to one**: the positive pion's densities have its valence numbers exactly when they
carry one net up quark at every scale; the down-antiquark and strangeness sum rules then follow. -/
theorem hasValenceNumbers_piPlus_iff (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F) :
    piPlus.HasValenceNumbers (F piPlus) ↔ ∀ Q2, PDF.valenceNumber (F piPlus) u Q2 = 1 := by
  rw [piPlus.hasValenceNumbers_iff_of_valenceQuark_ne_valenceAntiquark (F piPlus) (by simp),
    piPlus_valenceQuark, piPlus_valenceAntiquark]
  refine ⟨fun h => h.1, fun h => ⟨h, fun Q2 => ?_, fun i hu hd Q2 => ?_⟩⟩
  · rw [pdfValenceNumber_piPlus_d_eq_neg_u hC hI, h]
  · exact pdfValenceNumber_piPlus_eq_zero_of_ne hC hI hu hd Q2

/-! ### An isospin-breaking family with `u^{π⁺} = dbar^{π⁺}` -/

/-- The valence model with each neutral meson given the valence model of its isospin partner. It
satisfies the density assumptions and is charge-conjugation covariant, but it is not isospin
covariant: the neutral partner `d sbar` of `K⁺` carries the densities of `K⁺`. The charged pions
keep their valence models. -/
private def isospinBrokenValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    PDF.Pdf (Species LightFlavor) :=
  if M.charge = 0 then (M.swapFlavor LightFlavor.charge u d).valenceModelPdf
  else M.valenceModelPdf

private theorem assumptions_isospinBrokenValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    PDF.Assumptions (isospinBrokenValenceModelPdf M) := by
  unfold isospinBrokenValenceModelPdf
  split_ifs <;> exact PseudoscalarMeson.assumptions_valenceModelPdf _

/-- Charge conjugation preserves neutrality and commutes with the isospin exchange
(`PseudoscalarMeson.chargeConj_swapFlavor`), so the modification keeps charge-conjugation
covariance. -/
private theorem isChargeConjCovariant_isospinBrokenValenceModelPdf :
    IsChargeConjCovariant isospinBrokenValenceModelPdf := isChargeConjCovariant_iff.2 fun M => by
  simp only [isospinBrokenValenceModelPdf, PseudoscalarMeson.chargeConj_charge, neg_eq_zero]
  split_ifs
  · rw [← PseudoscalarMeson.chargeConj_swapFlavor, PseudoscalarMeson.chargeConj_valenceModelPdf]
  · rw [PseudoscalarMeson.chargeConj_valenceModelPdf]

/-- Isospin covariance fails at `K⁺`: its neutral isospin partner carries one net up quark, the
valence model of `K⁺`, where covariance would require none. -/
private theorem not_isSwapFlavorCovariant_isospinBrokenValenceModelPdf :
    ¬ IsSwapFlavorCovariant LightFlavor.charge u d isospinBrokenValenceModelPdf := by
  intro h
  have hc : (kPlus.swapFlavor LightFlavor.charge u d).charge = 0 := by
    rw [PseudoscalarMeson.swapFlavor_charge, kPlus_charge, kPlus_valenceQuark,
      kPlus_valenceAntiquark, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), charge_u, charge_d]
    norm_num
  have h1 :=
    congrArg (fun f => PDF.valenceNumber f u 0) ((isSwapFlavorCovariant_iff _ _ _).1 h kPlus)
  simp only [isospinBrokenValenceModelPdf, hc, kPlus_charge, one_ne_zero, ↓reduceIte,
    PseudoscalarMeson.swapFlavor_swapFlavor, PDF.valenceNumber_speciesSwapFlavor,
    Equiv.swap_apply_left] at h1
  rw [PseudoscalarMeson.hasValenceNumbers_iff.1 kPlus.hasValenceNumbers_valenceModelPdf,
    PseudoscalarMeson.hasValenceNumbers_iff.1 kPlus.hasValenceNumbers_valenceModelPdf,
    kPlus_valenceNumber] at h1
  norm_num at h1

/-- **`u^{π⁺} = dbar^{π⁺}` does not force the isospin limit, nor isospin covariance.** There is a
family of density assignments indexed by the breaking data, each satisfying the density assumptions
and charge-conjugation covariance, isospin covariant at every breaking data in the isospin limit,
whose assignment at breaking data `b` outside the isospin limit is not isospin covariant and still
has equal up-quark and down-antiquark densities in the positive pion, at every scale. In the
isospin limit the family is the valence model; away from it, the valence model with each neutral
meson given the valence model of its isospin partner, which leaves the charged pions untouched. The
breaking data `b` is that of the PDG MS-bar light-quark masses at `μ = 2 GeV`, `m_u = 2.16`,
`m_d = 4.70`, `m_s = 93.5` (in MeV). -/
theorem exists_not_isIsospinLimit_piPlus_quark_u_eq_antiquark_d :
    ∃ F : FlavorBreaking → PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor),
      (∀ b M, PDF.Assumptions (F b M)) ∧ (∀ b, IsChargeConjCovariant (F b)) ∧
        (∀ b, b.IsIsospinLimit → IsSwapFlavorCovariant LightFlavor.charge u d (F b)) ∧
          ∃ b, ¬ b.IsIsospinLimit ∧ ¬ IsSwapFlavorCovariant LightFlavor.charge u d (F b) ∧
            F b piPlus (.quark u) = F b piPlus (.antiquark d) := by
  classical
  have hb : ¬ (FlavorBreaking.ofMasses 2.16 4.70 93.5).IsIsospinLimit := by
    rw [FlavorBreaking.isIsospinLimit_ofMasses_iff]
    norm_num
  refine ⟨fun b => if b.IsIsospinLimit then PseudoscalarMeson.valenceModelPdf
      else isospinBrokenValenceModelPdf, fun b M => ?_, fun b => ?_, fun b hb' => ?_,
    FlavorBreaking.ofMasses 2.16 4.70 93.5, hb, ?_⟩
  · dsimp only
    split_ifs
    · exact PseudoscalarMeson.assumptions_valenceModelPdf M
    · exact assumptions_isospinBrokenValenceModelPdf M
  · dsimp only
    split_ifs
    · exact isChargeConjCovariant_valenceModelPdf
    · exact isChargeConjCovariant_isospinBrokenValenceModelPdf
  · simp only [hb', ↓reduceIte]
    exact isSwapFlavorCovariant_valenceModelPdf _ _ _
  · simp only [hb, ↓reduceIte]
    refine ⟨not_isSwapFlavorCovariant_isospinBrokenValenceModelPdf, ?_⟩
    simp only [isospinBrokenValenceModelPdf, piPlus_charge, one_ne_zero, ↓reduceIte]
    exact piPlus_quark_u_eq_antiquark_d isChargeConjCovariant_valenceModelPdf
      (isSwapFlavorCovariant_valenceModelPdf _ _ _)

end Meson
end Particles
end EpsilonEridani
