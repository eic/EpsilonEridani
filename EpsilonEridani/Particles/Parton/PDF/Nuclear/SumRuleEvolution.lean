/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Nuclear.NumberSumRule

/-!
# Scale independence of nuclear sum rules

Under momentum-conserving and flavour-wise valence-conserving moment-space evolution,
`NuclearPdf.MomentumSumRule.of_isMomentSolution` and `NuclearPdf.NumberSumRule.of_isMomentSolution`
give equivalence of imposing the momentum and flavour-by-flavour number constraints at a single
positive scale and imposing them at every positive scale. Integrability of the signed valence
combinations at positive scales is needed for the number sum rules, including zero net valence.
The target counts may be those of any nucleus, including the up and down counts and zero
net valence for all other flavours. The hypotheses are stated in terms of actual Mellin
moments solving the moment-space system, so the reduction of the density evolution to
that system is an input. As in `NuclearPdf.MomentumSumRule`, the momentum constraint is that the
flavour-summed per-nucleon momentum integral `∑_i ∫_0^A x f_i^A(x, Q²) dx` equals one.

## References

* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255, §2.
* K. J. Eskola, P. Paakkinen, H. Paukkunen and C. A. Salgado, *EPPS21: a global QCD analysis
  of nuclear parton distributions*, Eur. Phys. J. C **82** (2022) 413.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF.NuclearPdf

open Nuclei MeasureTheory
open QFT.Factorization.Evolution

variable {Flavor : Type} {nuc : Nucleus} [Fintype Flavor]

/-- Under momentum-conserving and flavour-wise valence-conserving moment-space evolution, with
integrable valence densities at positive scales, imposing the nuclear momentum and number sum
rules at any one positive scale is equivalent to imposing them at every positive scale. The
prescribed net valence counts `count` are fixed independently of the scale. -/
theorem sumRules_iff_forall_pos_of_isMomentSolution (f : NuclearPdf nuc (Species Flavor))
    (count : Flavor → ℝ) {Sm : DglapMomentSystem (Species Flavor)}
    {Sv : DglapMomentSystem Flavor} {Q0 : ℝ} (hQ0 : 0 < Q0)
    (hm : IsMomentSolution Sm momentumMomentIndex (momentVector f.perNucleus 1))
    (hmcol : ∀ j, ∑ i, Sm.gamma momentumMomentIndex i j = 0)
    (hv : IsMomentSolution Sv valenceMomentIndex (momentVector f.valencePdf.perNucleus 0))
    (hvrow : ∀ i j, Sv.gamma valenceMomentIndex i j = 0)
    (hi : ∀ i Q, 0 < Q →
      IntervalIntegrable (valenceDensity f.perNucleon i Q) volume 0 nuc.massNumber) :
    (f.MomentumSumRule Q0 ∧ ∀ i, f.NumberSumRule i Q0 (count i)) ↔
      ∀ Q, 0 < Q → f.MomentumSumRule Q ∧ ∀ i, f.NumberSumRule i Q (count i) := by
  constructor
  · rintro ⟨hm0, hv0⟩ Q hQ
    exact ⟨hm0.of_isMomentSolution hm hmcol hQ0 hQ,
      fun i => (hv0 i).of_isMomentSolution hv (hvrow i) hQ0 hQ (hi i Q hQ)⟩
  · exact fun h => h Q0 hQ0

end EpsilonEridani.Particles.Parton.PDF.NuclearPdf
