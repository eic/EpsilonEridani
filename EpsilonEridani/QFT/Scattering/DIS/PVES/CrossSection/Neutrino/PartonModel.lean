/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.Chirality
public import EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection.LeptonBeam

/-!
# The neutral-current neutrino cross section in the leading-order parton model

A neutrino has no electric charge, so only `Z` exchange contributes to its chiral channels
(`CrossSection.neutralCurrentChiralTermLO`). When `α`, `x` and `Q²` are nonzero, the cross section
of a left-handed neutrino is
`G_F²/π (M_Z²/(M_Z²+Q²))² Σᵢ (g_{L,i}² (w qᵢ + w' qbarᵢ) + g_{R,i}² (w' qᵢ + w qbarᵢ))`, with
`w = 1 - μ`, `w' = (1-y)² - μ` (`Inclusive.partonAngularWeight`) and the target-mass term
`μ = M² x² y² / Q²`
(`CrossSection.leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false`). For a
right-handed antineutrino `w` and `w'` are exchanged
(`CrossSection.antileptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_true`). The opposite
helicities have no neutral-current cross section (`CrossSection.leptonNeutralCurrent_zero_true`,
`CrossSection.antileptonNeutralCurrent_zero_false`).

## References

* R. Gandhi, C. Quigg, M. H. Reno and I. Sarcevic, *Neutrino interactions at ultrahigh energies*,
  Phys. Rev. D **58** (1998) 093009, arXiv:hep-ph/9807264.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection

open Electroweak
open Particles.Parton (Species)
open Particles.Parton.PDF (Pdf)

variable {Flavor : Type} [Fintype Flavor] (α GF mZ s2 M x Q2 y : ℝ) (e : Flavor → ℝ)
  (c : Flavor → VectorAxialCouplings) (f : Pdf (Species Flavor))

/-- **The leading-order neutrino cross section.** On the leading-order structure functions of a
target with parton densities `f` and quark couplings `c`, for nonzero `α`, `x` and `Q²`, a
left-handed neutrino has the neutral-current cross section
`G_F²/π (M_Z²/(M_Z²+Q²))² Σᵢ (g_{L,i}² (w qᵢ + w' qbarᵢ) + g_{R,i}² (w' qᵢ + w qbarᵢ))`, with
`w = 1 - μ`, `w' = (1-y)² - μ` and `μ = M² x² y² / Q²`. The two weighted sums of densities are
`chiralWeightedDensityLO` at the quark chiralities `L` and `R`. The quark charges `e` do not
enter. -/
theorem leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false (hα : α ≠ 0)
    (hx : x ≠ 0) (hQ : Q2 ≠ 0) :
    leptonNeutralCurrent α GF mZ s2 M x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2)
        false 0 =
      GF ^ 2 / Real.pi * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        ∑ i, ((c i).gL ^ 2 * chiralWeightedDensityLO M x Q2 y f false false i +
          (c i).gR ^ 2 * chiralWeightedDensityLO M x Q2 y f false true i) := by
  rw [leptonNeutralCurrent_zero_eq_neutralCurrent, neutralCurrent_eq_sum_chiralTermLO]
  simp only [Fintype.sum_bool,
    neutralCurrentChiralTermLO_charge_zero_zPhotonRatio (hα := hα) (hx := hx) (hQ := hQ),
    VectorAxialCouplings.helicityCoupling_true, VectorAxialCouplings.helicityCoupling_false,
    VectorAxialCouplings.gL_def { gV := 1 / 2, gA := 1 / 2 }, ← mul_add,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The leading-order antineutrino cross section.** For a right-handed antineutrino, under the
same hypotheses, the weights `w = 1 - μ` and `w' = (1-y)² - μ` of
`leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false` are exchanged. -/
theorem antileptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_true (hα : α ≠ 0)
    (hx : x ≠ 0) (hQ : Q2 ≠ 0) :
    antileptonNeutralCurrent α GF mZ s2 M x Q2 y (neutralCurrentStructureFunctionsLO e c f x Q2)
        true 0 =
      GF ^ 2 / Real.pi * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 *
        ∑ i, ((c i).gL ^ 2 * chiralWeightedDensityLO M x Q2 y f true false i +
          (c i).gR ^ 2 * chiralWeightedDensityLO M x Q2 y f true true i) := by
  -- This is the neutrino formula at the parity-conjugate quark couplings, which exchange `g_L`
  -- and `g_R`.
  rw [antileptonNeutralCurrent_eq_leptonNeutralCurrent_parityConj_not, Bool.not_true,
    neutralCurrentStructureFunctionsLO_parityConj,
    leptonNeutralCurrent_neutralCurrentStructureFunctionsLO_zero_false (hα := hα)
      (hx := hx) (hQ := hQ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [VectorAxialCouplings.parityConj_gL, VectorAxialCouplings.parityConj_gR, add_comm,
    ← chiralWeightedDensityLO_not_not M x Q2 y f false true,
    ← chiralWeightedDensityLO_not_not M x Q2 y f false false,
    Bool.not_true, Bool.not_false]

end EpsilonEridani.QFT.Scattering.DIS.PVES.CrossSection
