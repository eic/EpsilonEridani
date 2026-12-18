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

Under momentum-conserving moment-space evolution, the momentum sum rule is independent of
the positive hard scale. In the per-nucleus momentum fraction `x_A = x / A`, the Mellin
index carrying this rule is `1`, in the convention where the moment weight is `x_A ^ n`.
The vanishing column sums of the anomalous-dimension matrix at that index conserve the
total momentum. The nuclear rescaling lemma identifies it with the total momentum in
the per-nucleon convention, where the integration extends to `A`.

For the number sum rules the moment weight is `1` (index `0`), and the evolution acts on
the signed valence combinations. When the corresponding anomalous-dimension rows vanish,
each valence number is conserved. Integrability of the valence combinations at positive
scales is needed for the number sum rules themselves, including zero net valence.

Together these facts give equivalence of imposing the momentum and flavour-by-flavour
number constraints at a single positive scale and imposing them at every positive scale.
The target counts may be those of any nucleus, including the up and down counts and zero
net valence for all other flavours. The hypotheses are stated in terms of actual Mellin
moments solving the moment-space system, so the reduction of the density evolution to
that system is an input. As in `NuclearPdf.MomentumSumRule`, the momentum constraint is
the equality of total moment integrals.

The conservation results use `Evolution.momentum_sumRule_conserved` and
`NuclearPdf.NumberSumRule.of_isMomentSolution`.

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

/-- The total per-nucleon momentum moment is conserved between positive hard scales if the
per-nucleus momentum moments solve the moment-space evolution with vanishing column sums. -/
theorem sum_integral_mul_perNucleon_eq_of_isMomentSolution (f : NuclearPdf nuc Flavor)
    {S : DglapMomentSystem Flavor}
    (hF : IsMomentSolution S momentumMomentIndex (momentVector f.perNucleus 1))
    (hcol : ∀ j, ∑ i, S.gamma momentumMomentIndex i j = 0)
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) :
    ∑ i, ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q1 =
      ∑ i, ∫ x in (0 : ℝ)..nuc.massNumber, x * f.perNucleon i x Q2 := by
  have h := momentum_sumRule_conserved S hcol _ hF (Real.log Q1) (Real.log Q2)
  apply Complex.ofReal_injective
  simpa only [momentVector, Real.exp_log hQ1, Real.exp_log hQ2, mellinMoment_one_perNucleus,
    Complex.ofReal_sum] using h

/-- A nuclear momentum sum rule at one positive hard scale holds at another positive scale under
momentum-conserving moment-space evolution. -/
theorem MomentumSumRule.of_isMomentSolution {f : NuclearPdf nuc Flavor}
    {S : DglapMomentSystem Flavor} {Q1 Q2 : ℝ} (h : f.MomentumSumRule Q1)
    (hF : IsMomentSolution S momentumMomentIndex (momentVector f.perNucleus 1))
    (hcol : ∀ j, ∑ i, S.gamma momentumMomentIndex i j = 0)
    (hQ1 : 0 < Q1) (hQ2 : 0 < Q2) : f.MomentumSumRule Q2 := by
  rw [momentumSumRule_iff] at h ⊢
  exact (f.sum_integral_mul_perNucleon_eq_of_isMomentSolution hF hcol hQ1 hQ2).symm.trans h

/-- Under momentum-conserving and flavour-wise valence-conserving moment-space evolution, with
integrable valence densities at positive scales, imposing the nuclear momentum and number sum
rules at any one positive scale is equivalent to imposing them at every positive scale. The
prescribed net valence counts `count` are fixed independently of the scale. -/
theorem sumRules_iff_forall_pos (f : NuclearPdf nuc (Species Flavor))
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
