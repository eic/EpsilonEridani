/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Meson.Pdf.Isospin

/-!
# SU(3) flavour relations between the pion and kaon densities

The parton densities of the pseudoscalar mesons are an assignment
`F : PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)`, as in
`EpsilonEridani.Particles.Meson.Pdf.Isospin`. The SU(3) flavour limit, in which the up, down and
strange quarks are degenerate, makes the exchange of down and strange a symmetry. Down and strange
carry the same charge `-1/3`, so this exchange preserves the charge of every meson, and it is
stated as the covariance `IsSwapFlavorCovariant LightFlavor.charge d s F`: the densities of the
meson with down and strange exchanged in its valence content are the meson's densities with down
and strange exchanged over the species.

Exchanging down and strange sends `π⁺ = u dbar` to the meson `u sbar` with the pion's mass and
decay constant, `piPlus.swapFlavor LightFlavor.charge d s`. It has the valence content, the
charge and the net valence numbers of `K⁺` (`piPlus_swapFlavor_d_s_valenceNumber`), and it is the
positive kaon of the SU(3) limit, where the kaon is degenerate with the pion. It is not the
physical `kPlus`, whose mass and decay constant are those measured away from the limit
(`piPlus_swapFlavor_d_s_ne_kPlus`); a relation between a density of the pion and one of the kaon
is a statement in the SU(3) limit, and so is made about this meson.

Under the covariance, the up-quark density of the SU(3)-limit kaon is that of the positive pion,
and its strange-antiquark density is the pion's down-antiquark density
(`piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u`,
`piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d`), at every momentum fraction and every
scale; with charge-conjugation and isospin covariance as well, the kaon's up-quark density is its
strange-antiquark density (`piPlus_swapFlavor_d_s_quark_u_eq_antiquark_s`). For a family of
assignments indexed by the breaking data, covariant in the SU(3) limit, the relations hold at
breaking data in that limit and nothing is asserted away from it
(`piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u_of_isSU3Limit`). The kaon then carries the
valence numbers of `K⁺` exactly when the pion carries those of `π⁺`, by the general
`IsSwapFlavorCovariant.hasValenceNumbers_swapFlavor_iff`.

Away from the SU(3) limit the relations fail, while every sum rule survives
(`exists_not_isSU3Limit_kPlus_quark_u_ne_piPlus_quark_u`). There is a family of assignments, each
satisfying the density assumptions, the valence sum rules of every meson and the momentum sum
rule, charge-conjugation covariant and isospin covariant, and SU(3) covariant in the SU(3) limit,
in which at every breaking data outside the SU(3) limit — the isospin limit included — the
up-quark density of the kaon differs from that of the positive pion, for the SU(3)-limit kaon and
for the physical `kPlus` alike. In the SU(3) limit the family is the valence model
`PseudoscalarMeson.valenceModelPdf`; away from it, each meson with a strange valence flavour
carries, in place of the shape `1 - x`, the shape `(2/3) (1 - x)^2 (1 + 5 x)` of
`PDF.momentMatchedExponentTwoModelPdf`, which has the same number and momentum moments. The ratio
of the kaon's to the pion's up-quark density is therefore not fixed by any symmetry away from the
limit.

## Main results

* `piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u`,
  `piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d`: under down-strange covariance, the
  up-quark and strange-antiquark densities of the SU(3)-limit kaon are the up-quark and
  down-antiquark densities of the positive pion.
* `piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u_of_isSU3Limit`,
  `piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d_of_isSU3Limit`: the same relations for
  a family of assignments covariant in the SU(3) limit, at breaking data in that limit.
* `piPlus_swapFlavor_d_s_quark_u_eq_antiquark_s`: under charge-conjugation, isospin and
  down-strange covariance, the up-quark density of the SU(3)-limit kaon is its strange-antiquark
  density.
* `exists_not_isSU3Limit_kPlus_quark_u_ne_piPlus_quark_u`: the relations hold in the SU(3) limit
  only; outside it, a family satisfying every sum rule and both other covariances violates them.

## References

* J. T. Londergan, J. C. Peng and A. W. Thomas, *Charge symmetry at the partonic level*,
  Rev. Mod. Phys. 82 (2010) 2009: flavour symmetries among parton densities and their breaking.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Meson

open Parton Parton.LightFlavor

variable {F : PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)}

/-! ### The SU(3) relations -/

/-- **In the SU(3) limit, the up-quark density of the kaon is that of the positive pion**: under
covariance under the exchange of down and strange, the up-quark density of the down-strange
partner of `π⁺` (the SU(3)-limit `K⁺ = u sbar`) is the up-quark density of `π⁺`, at every
momentum fraction and every scale. -/
theorem piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u
    (hS : IsSwapFlavorCovariant LightFlavor.charge d s F) :
    F (piPlus.swapFlavor LightFlavor.charge d s) (.quark u) = F piPlus (.quark u) := by
  funext x Q2
  rw [hS.swapFlavor_apply, Species.map_quark,
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]

/-- **In the SU(3) limit, the strange-antiquark density of the kaon is the down-antiquark density
of the positive pion**: under covariance under the exchange of down and strange, at every momentum
fraction and every scale. -/
theorem piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d
    (hS : IsSwapFlavorCovariant LightFlavor.charge d s F) :
    F (piPlus.swapFlavor LightFlavor.charge d s) (.antiquark s) = F piPlus (.antiquark d) := by
  funext x Q2
  rw [hS.swapFlavor_apply, Species.map_antiquark, Equiv.swap_apply_right]

/-- The form of `piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u` for a family `F` of density
assignments indexed by the breaking data, whose assignment `F b` is covariant under the exchange
of down and strange if `b` is in the SU(3) limit (an implication from the vanishing of both
breaking parameters, asserting nothing away from the limit). -/
theorem piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u_of_isSU3Limit
    {F : FlavorBreaking → PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)}
    {b : FlavorBreaking} (hS : b.IsSU3Limit → IsSwapFlavorCovariant LightFlavor.charge d s (F b))
    (hb : b.IsSU3Limit) :
    F b (piPlus.swapFlavor LightFlavor.charge d s) (.quark u) = F b piPlus (.quark u) :=
  piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u (hS hb)

/-- The form of `piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d` for a family `F` of
density assignments indexed by the breaking data, covariant under the exchange of down and
strange in the SU(3) limit. -/
theorem piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d_of_isSU3Limit
    {F : FlavorBreaking → PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor)}
    {b : FlavorBreaking} (hS : b.IsSU3Limit → IsSwapFlavorCovariant LightFlavor.charge d s (F b))
    (hb : b.IsSU3Limit) :
    F b (piPlus.swapFlavor LightFlavor.charge d s) (.antiquark s) = F b piPlus (.antiquark d) :=
  piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d (hS hb)

/-- **The up-quark density of the SU(3)-limit kaon is its strange-antiquark density** under
charge-conjugation, isospin and down-strange covariance: it is the pion's up-quark density, which
is the pion's down-antiquark density (`piPlus_quark_u_eq_antiquark_d`), which is the kaon's
strange-antiquark density. -/
theorem piPlus_swapFlavor_d_s_quark_u_eq_antiquark_s (hC : IsChargeConjCovariant F)
    (hI : IsSwapFlavorCovariant LightFlavor.charge u d F)
    (hS : IsSwapFlavorCovariant LightFlavor.charge d s F) :
    F (piPlus.swapFlavor LightFlavor.charge d s) (.quark u) =
      F (piPlus.swapFlavor LightFlavor.charge d s) (.antiquark s) := by
  rw [piPlus_swapFlavor_d_s_quark_u_eq_piPlus_quark_u hS, piPlus_quark_u_eq_antiquark_d hC hI,
    piPlus_swapFlavor_d_s_antiquark_s_eq_piPlus_antiquark_d hS]

/-! ### An SU(3)-breaking family with the sum rules intact -/

/-- The valence-model weighting of the moment-matched shape of exponent two: the shape
`(2/3) (1 - x)^2 (1 + 5 x)` in place of `1 - x` on the valence quark, the valence antiquark and
the gluon of `M`. -/
private def exponentTwoValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    PDF.Pdf (Species LightFlavor) :=
  PDF.weight M.valenceModelWeight (PDF.momentMatchedExponentTwoModelPdf (Species LightFlavor))

private theorem assumptions_exponentTwoValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    PDF.Assumptions (exponentTwoValenceModelPdf M) :=
  (PDF.assumptions_momentMatchedExponentTwoModelPdf _).weight M.valenceModelWeight_nonneg

private theorem hasValenceNumbers_exponentTwoValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    M.HasValenceNumbers (exponentTwoValenceModelPdf M) :=
  M.hasValenceNumbers_weight_valenceModelWeight
    (fun _ => PDF.mellinMoment_zero_momentMatchedExponentTwoModelPdf _ _ _)
    fun _ => PDF.mellinMoment_zero_momentMatchedExponentTwoModelPdf _ _ _

private theorem sum_mellinMoment_one_exponentTwoValenceModelPdf
    (M : PseudoscalarMeson LightFlavor) (Q2 : ℝ) :
    ∑ t, PDF.mellinMoment (exponentTwoValenceModelPdf M) 1 t Q2 = 1 := by
  simp only [exponentTwoValenceModelPdf, PDF.mellinMoment_weight,
    PDF.mellinMoment_one_momentMatchedExponentTwoModelPdf, ← Finset.sum_mul,
    PseudoscalarMeson.sum_valenceModelWeight]
  norm_num

private theorem chargeConj_exponentTwoValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    exponentTwoValenceModelPdf M.chargeConj = PDF.chargeConj (exponentTwoValenceModelPdf M) :=
  M.weight_chargeConj_valenceModelWeight_of_chargeConj_eq <| by
    rw [PDF.chargeConj_eq_comap, PDF.comap_momentMatchedExponentTwoModelPdf]

private theorem swapFlavor_exponentTwoValenceModelPdf (M : PseudoscalarMeson LightFlavor)
    (i j : LightFlavor) :
    exponentTwoValenceModelPdf (M.swapFlavor LightFlavor.charge i j) =
      PDF.speciesSwapFlavor i j (exponentTwoValenceModelPdf M) := by
  rw [exponentTwoValenceModelPdf, exponentTwoValenceModelPdf, PDF.speciesSwapFlavor_weight,
    PDF.speciesSwapFlavor_eq_comap, PDF.comap_momentMatchedExponentTwoModelPdf,
    PseudoscalarMeson.swapFlavor_valenceModelWeight]

/-- The valence model, with each meson that has a strange valence flavour given the moment-matched
shape of exponent two instead. Strangeness is kept by charge conjugation and by the exchange of
up and down, so the family is covariant under both, but not under the exchange of down and
strange, which sends `π⁺`, with no strange valence flavour, to a kaon, with one. -/
private def su3BrokenValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    PDF.Pdf (Species LightFlavor) :=
  if M.valenceQuark = s ∨ M.valenceAntiquark = s then exponentTwoValenceModelPdf M
  else M.valenceModelPdf

private theorem assumptions_su3BrokenValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    PDF.Assumptions (su3BrokenValenceModelPdf M) := by
  unfold su3BrokenValenceModelPdf
  split_ifs
  · exact assumptions_exponentTwoValenceModelPdf M
  · exact M.assumptions_valenceModelPdf

private theorem hasValenceNumbers_su3BrokenValenceModelPdf (M : PseudoscalarMeson LightFlavor) :
    M.HasValenceNumbers (su3BrokenValenceModelPdf M) := by
  unfold su3BrokenValenceModelPdf
  split_ifs
  · exact hasValenceNumbers_exponentTwoValenceModelPdf M
  · exact M.hasValenceNumbers_valenceModelPdf

private theorem sum_mellinMoment_one_su3BrokenValenceModelPdf (M : PseudoscalarMeson LightFlavor)
    (Q2 : ℝ) : ∑ t, PDF.mellinMoment (su3BrokenValenceModelPdf M) 1 t Q2 = 1 := by
  unfold su3BrokenValenceModelPdf
  split_ifs
  · exact sum_mellinMoment_one_exponentTwoValenceModelPdf M Q2
  · exact M.sum_mellinMoment_one_valenceModelPdf Q2

private theorem isChargeConjCovariant_su3BrokenValenceModelPdf :
    IsChargeConjCovariant su3BrokenValenceModelPdf := isChargeConjCovariant_iff.2 fun M => by
  simp only [su3BrokenValenceModelPdf, PseudoscalarMeson.chargeConj_valenceQuark,
    PseudoscalarMeson.chargeConj_valenceAntiquark, or_comm (a := M.valenceAntiquark = s)]
  split_ifs
  · exact chargeConj_exponentTwoValenceModelPdf M
  · exact M.chargeConj_valenceModelPdf

private theorem isSwapFlavorCovariant_u_d_su3BrokenValenceModelPdf :
    IsSwapFlavorCovariant LightFlavor.charge u d su3BrokenValenceModelPdf :=
  (isSwapFlavorCovariant_iff _ _ _).2 fun M => by
  have hs : Equiv.swap u d s = s := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [su3BrokenValenceModelPdf, PseudoscalarMeson.swapFlavor_valenceQuark,
    PseudoscalarMeson.swapFlavor_valenceAntiquark, Equiv.swap_apply_eq_iff, hs]
  split_ifs
  · exact swapFlavor_exponentTwoValenceModelPdf M u d
  · exact M.swapFlavor_valenceModelPdf _ u d

/-- In the broken family the up-quark density of any meson `u sbar` at `x = 1/2` is `7/6`, where
that of `π⁺` is `1`. -/
private theorem su3BrokenValenceModelPdf_quark_u_ne_piPlus {K : PseudoscalarMeson LightFlavor}
    (hq : K.valenceQuark = u) (ha : K.valenceAntiquark = s) :
    su3BrokenValenceModelPdf K (.quark u) ≠ su3BrokenValenceModelPdf piPlus (.quark u) := by
  intro h
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := congr_fun₂ h (1 / 2) 0
  simp only [su3BrokenValenceModelPdf, hq, ha, or_true, ↓reduceIte, piPlus_valenceQuark,
    piPlus_valenceAntiquark, exponentTwoValenceModelPdf, PDF.weight_apply,
    PseudoscalarMeson.valenceModelWeight_quark,
    PDF.momentMatchedExponentTwoModelPdf_apply_of_mem_Icc _ hx, reduceCtorEq, or_self,
    PseudoscalarMeson.valenceModelPdf_apply, PDF.modelPdf_apply_of_mem_Icc _ _ _ hx] at h1
  norm_num at h1

/-- **The SU(3) relations fail away from the SU(3) limit, while every sum rule survives.** There is
a family of density assignments indexed by the breaking data, each satisfying the density
assumptions, giving every meson its valence numbers and obeying the momentum sum rule, each
charge-conjugation covariant and covariant under the exchange of up and down, and covariant under
the exchange of down and strange at every breaking data in the SU(3) limit, such that at every
breaking data outside the SU(3) limit the up-quark density of the kaon differs from that of the
positive pion: for the SU(3)-limit kaon `piPlus.swapFlavor LightFlavor.charge d s` and for the
physical `kPlus`. Since the family is isospin covariant everywhere, the isospin limit alone does
not give the relations. In the SU(3) limit the family is the valence model; away from it, the
mesons with a strange valence flavour carry a shape of exponent two with the number and momentum
moments of the valence model's. -/
theorem exists_not_isSU3Limit_kPlus_quark_u_ne_piPlus_quark_u :
    ∃ F : FlavorBreaking → PseudoscalarMeson LightFlavor → PDF.Pdf (Species LightFlavor),
      (∀ b M, PDF.Assumptions (F b M)) ∧
      (∀ b (M : PseudoscalarMeson LightFlavor), M.HasValenceNumbers (F b M)) ∧
      (∀ b M Q2, ∑ t, PDF.mellinMoment (F b M) 1 t Q2 = 1) ∧
      (∀ b, IsChargeConjCovariant (F b)) ∧
      (∀ b, IsSwapFlavorCovariant LightFlavor.charge u d (F b)) ∧
      (∀ b, b.IsSU3Limit → IsSwapFlavorCovariant LightFlavor.charge d s (F b)) ∧
      ∀ b, ¬ b.IsSU3Limit →
        F b (piPlus.swapFlavor LightFlavor.charge d s) (.quark u) ≠ F b piPlus (.quark u) ∧
          F b kPlus (.quark u) ≠ F b piPlus (.quark u) := by
  classical
  refine ⟨fun b : FlavorBreaking => if b.IsSU3Limit then PseudoscalarMeson.valenceModelPdf
      else su3BrokenValenceModelPdf, fun b M => ?_, fun b M => ?_, fun b M Q2 => ?_, fun b => ?_,
    fun b => ?_, fun b hb => ?_, fun b hb => ?_⟩ <;> dsimp only
  · split_ifs
    · exact M.assumptions_valenceModelPdf
    · exact assumptions_su3BrokenValenceModelPdf M
  · split_ifs
    · exact M.hasValenceNumbers_valenceModelPdf
    · exact hasValenceNumbers_su3BrokenValenceModelPdf M
  · split_ifs
    · exact M.sum_mellinMoment_one_valenceModelPdf Q2
    · exact sum_mellinMoment_one_su3BrokenValenceModelPdf M Q2
  · split_ifs
    · exact isChargeConjCovariant_valenceModelPdf
    · exact isChargeConjCovariant_su3BrokenValenceModelPdf
  · split_ifs
    · exact isSwapFlavorCovariant_valenceModelPdf _ _ _
    · exact isSwapFlavorCovariant_u_d_su3BrokenValenceModelPdf
  · simp only [hb, ↓reduceIte]
    exact isSwapFlavorCovariant_valenceModelPdf _ _ _
  · simp only [hb, ↓reduceIte]
    exact ⟨su3BrokenValenceModelPdf_quark_u_ne_piPlus piPlus_swapFlavor_d_s_valenceQuark
        piPlus_swapFlavor_d_s_valenceAntiquark,
      su3BrokenValenceModelPdf_quark_u_ne_piPlus kPlus_valenceQuark kPlus_valenceAntiquark⟩

end Meson
end Particles
end EpsilonEridani
