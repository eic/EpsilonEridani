/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Fragmentation.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.SpinDensityC

/-!
# Positivity bounds for the fragmentation into a spin-1/2 hadron

At fixed hadron species `h`, parton flavour `i`, momentum fraction `z` and scale `Q²`, the
fragmentation of a quark into a spin-1/2 hadron (a `Λ` hyperon, say) is described by a `4 × 4`
hermitian matrix in the helicity basis `idxPP, idxPM, idxMP, idxMM` of
`EpsilonEridani.Particles.Parton.PDF.SpinDensity`, read with the produced hadron in place of the
nucleon: the index `(Λ, λ)` is the pair of hadron and quark helicity. The diagonal entry at
`(Λ, λ)` is the number density in `z` of hadrons of helicity `Λ` produced by a quark of helicity
`λ`, and the double-helicity-flip entry is the transversity transfer.

The matrix is a sum over the unobserved final states `X` accompanying the hadron of products of
the amplitudes `⟨0| ψ |h X⟩` and their conjugates, so it is positive semidefinite. A family of
such matrices is therefore a family of `SpinDensityC`, and the three leading-twist collinear
fragmentation functions are read off it with the normalisations of the distribution case:

* the unpolarized fragmentation function `D₁` (`fragOfSpinDensityC`), averaged over the quark
  helicity and summed over the hadron helicity;
* the longitudinal spin transfer `G₁L` (`helicityFragOfSpinDensityC`), the helicity-weighted
  combination of the diagonal entries;
* the transverse spin transfer `H₁` (`transversityOfSpinDensityC`), the double-flip entry,
  complex in general. It is real under parity invariance
  (`SpinDensityC.IsParityInvariant.im_transversity`); no time-reversal argument is available
  here, since in a fragmentation correlator the hadron is an out-state.

The three readings follow `pdfOfSpinDensity`, `helicityPdfOfSpinDensity` and
`transversityPdfOfSpinDensity` of `EpsilonEridani.Particles.Parton.PDF.Positivity`, over the
complex `SpinDensityC` rather than the real `SpinDensity`, so that `H₁` is complex-valued.
Conversely, for given functions `D₁`, `G₁L` and `H₁` obeying `2 ‖H₁‖ ≤ D₁ + G₁L` and
`G₁L ≤ D₁` pointwise, `spinDensityCOfFrag` builds a family of helicity matrices with that
leading-twist triple, pointwise by `SpinDensityC.ofCollinear` (zero off the diagonal except at
the corner `(idxPP, idxMM)` and its conjugate), and the three readings recover the triple
(`fragOfSpinDensityC_spinDensityCOfFrag`, `helicityFragOfSpinDensityC_spinDensityCOfFrag`,
`transversityOfSpinDensityC_spinDensityCOfFrag`).

Positive semidefiniteness alone gives the fragmentation analogues of the distribution bounds:
`D₁ ≥ 0` (`fragOfSpinDensityC_nonneg`), `|G₁L| ≤ D₁` (`abs_helicityFrag_le_frag`), the Soffer-type
bound `2 ‖H₁‖ ≤ D₁ + G₁L` (`soffer_bound_frag`) and `‖H₁‖ ≤ D₁` (`norm_transversity_le_frag`).
Consequently the `nonneg` field of `EpsilonEridani.Particles.Fragmentation.Assumptions` is a
theorem for `D₁`, which satisfies the bundle exactly when it has the support property
(`assumptions_fragOfSpinDensityC_iff`). The fragmentation bundle has no analytic fields, so this is
an iff, unlike the distribution case, where `SpinDensityAssumptions` also carries measurability and
integrability. When `D₁` satisfies `Assumptions`, `G₁L` and `H₁` vanish off the unit interval
(`helicityFragOfSpinDensityC_eq_zero_of_not_mem_unitInterval`,
`transversityOfSpinDensityC_eq_zero_of_not_mem_unitInterval`). Under the momentum sum rule for
`D₁`, the first moment of `G₁L` of each hadron species is at most one in absolute value
(`MomentumSumRuleAt.abs_zMoment_one_helicityFrag_le_one`), and so is the first moment of `‖H₁‖`
(`normTransversityFragOfSpinDensityC`, `MomentumSumRuleAt.zMoment_one_normTransversityFrag_le_one`),
both instances of the general
`MomentumSumRuleAt.abs_zMoment_one_le_one`.

Every statement is at fixed `(z, Q²)` or, for the moments, at fixed `Q²`, and nothing here claims
that the bounds survive evolution.

## References

* A. Bacchetta, M. Boglione, A. Henneman and P. J. Mulders, *Bounds on transverse momentum
  dependent distribution and fragmentation functions*, Phys. Rev. Lett. **85** (2000) 712
  (arXiv:hep-ph/9912490).
* A. Metz and A. Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. **91** (2016)
  136 (arXiv:1607.02521), §2.
* J. Soffer, *Positivity constraints for spin-dependent parton distributions*,
  Phys. Rev. Lett. **74** (1995) 1292 (arXiv:hep-ph/9409254).
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Fragmentation

open Parton.PDF (SpinDensityC)

variable {Hadron Flavor : Type} (ρ : Hadron → Flavor → ℝ → ℝ → SpinDensityC)

/-! ### The leading-twist fragmentation functions of a helicity-matrix family -/

/-- The unpolarized fragmentation function `D₁` of a family of fragmentation helicity matrices,
indexed by hadron species, parton flavour, `z` and `Q²`. -/
def fragOfSpinDensityC : Frag Hadron Flavor :=
  fun h i z Q2 => (ρ h i z Q2).f1

/-- The longitudinal spin-transfer fragmentation function `G₁L` of a family of fragmentation
helicity matrices. It has the index conventions of `Frag` but is not non-negative. -/
def helicityFragOfSpinDensityC : Frag Hadron Flavor :=
  fun h i z Q2 => (ρ h i z Q2).deltaQ

/-- The transverse spin-transfer fragmentation function `H₁` of a family of fragmentation
helicity matrices, the complex double-helicity-flip entry. It is complex-valued, so it is not a
`Frag`. -/
def transversityOfSpinDensityC : Hadron → Flavor → ℝ → ℝ → ℂ :=
  fun h i z Q2 => (ρ h i z Q2).transversity

/-- The modulus `‖H₁‖` of the transverse spin transfer of a family of fragmentation helicity
matrices, as a real `Frag`, the form in which its moments are taken. -/
def normTransversityFragOfSpinDensityC : Frag Hadron Flavor :=
  fun h i z Q2 => ‖(ρ h i z Q2).transversity‖

@[simp]
lemma fragOfSpinDensityC_apply (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    fragOfSpinDensityC ρ h i z Q2 = (ρ h i z Q2).f1 := (rfl)

@[simp]
lemma helicityFragOfSpinDensityC_apply (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    helicityFragOfSpinDensityC ρ h i z Q2 = (ρ h i z Q2).deltaQ := (rfl)

@[simp]
lemma transversityOfSpinDensityC_apply (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    transversityOfSpinDensityC ρ h i z Q2 = (ρ h i z Q2).transversity := (rfl)

@[simp]
lemma normTransversityFragOfSpinDensityC_apply (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    normTransversityFragOfSpinDensityC ρ h i z Q2 = ‖(ρ h i z Q2).transversity‖ := (rfl)

/-! ### The helicity-matrix family of given fragmentation functions -/

section OfFrag

variable (D G : Frag Hadron Flavor) (H : Hadron → Flavor → ℝ → ℝ → ℂ)
  (hS : ∀ h i z Q2, 2 * ‖H h i z Q2‖ ≤ D h i z Q2 + G h i z Q2)
  (hG : ∀ h i z Q2, G h i z Q2 ≤ D h i z Q2)

/-- A family of fragmentation helicity matrices whose leading-twist triple is `(D, G, H)`, built
pointwise by `SpinDensityC.ofCollinear` (zero off the diagonal except at the corner
`(idxPP, idxMM)` and its conjugate); the triple does not determine the matrix. The hypotheses
are the Soffer-type bound and `G ≤ D`, which with `soffer_bound_frag` and
`abs_helicityFrag_le_frag` are exactly the conditions for three such functions to come from a
helicity-matrix family, pointwise by `SpinDensityC.exists_spinDensityC_iff`. -/
def spinDensityCOfFrag : Hadron → Flavor → ℝ → ℝ → SpinDensityC :=
  fun h i z Q2 => SpinDensityC.ofCollinear (D h i z Q2) (G h i z Q2) (H h i z Q2) (hS h i z Q2)
    (hG h i z Q2)

@[simp]
lemma spinDensityCOfFrag_apply (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    spinDensityCOfFrag D G H hS hG h i z Q2 =
      SpinDensityC.ofCollinear (D h i z Q2) (G h i z Q2) (H h i z Q2) (hS h i z Q2)
        (hG h i z Q2) :=
  (rfl)

/-- The unpolarized fragmentation function of `spinDensityCOfFrag D G H` is `D`. -/
@[simp]
lemma fragOfSpinDensityC_spinDensityCOfFrag :
    fragOfSpinDensityC (spinDensityCOfFrag D G H hS hG) = D := by
  funext h i z Q2
  simp

/-- The longitudinal spin transfer of `spinDensityCOfFrag D G H` is `G`. -/
@[simp]
lemma helicityFragOfSpinDensityC_spinDensityCOfFrag :
    helicityFragOfSpinDensityC (spinDensityCOfFrag D G H hS hG) = G := by
  funext h i z Q2
  simp

/-- The transverse spin transfer of `spinDensityCOfFrag D G H` is `H`. -/
@[simp]
lemma transversityOfSpinDensityC_spinDensityCOfFrag :
    transversityOfSpinDensityC (spinDensityCOfFrag D G H hS hG) = H := by
  funext h i z Q2
  simp

end OfFrag

/-! ### Pointwise positivity bounds -/

section Pointwise

variable (h : Hadron) (i : Flavor) (z Q2 : ℝ)

/-- **Positivity of `D₁`.** The unpolarized fragmentation function of a helicity-matrix family is
non-negative, at every `z`; compare the `nonneg` field of `Assumptions`, which posits it. -/
theorem fragOfSpinDensityC_nonneg : 0 ≤ fragOfSpinDensityC ρ h i z Q2 :=
  (ρ h i z Q2).f1_nonneg

/-- **Spin-transfer dominance.** `|G₁L| ≤ D₁` at fixed `(z, Q²)`. -/
theorem abs_helicityFrag_le_frag :
    |helicityFragOfSpinDensityC ρ h i z Q2| ≤ fragOfSpinDensityC ρ h i z Q2 :=
  (ρ h i z Q2).abs_deltaQ_le_f1

/-- **The Soffer-type bound for fragmentation.** `2 ‖H₁‖ ≤ D₁ + G₁L` at fixed `(z, Q²)`, from
positive semidefiniteness alone. -/
theorem soffer_bound_frag :
    2 * ‖transversityOfSpinDensityC ρ h i z Q2‖ ≤
      fragOfSpinDensityC ρ h i z Q2 + helicityFragOfSpinDensityC ρ h i z Q2 :=
  (ρ h i z Q2).soffer_bound

/-- The transverse spin transfer is bounded by the unpolarized fragmentation function:
`‖H₁‖ ≤ D₁` at fixed `(z, Q²)`. -/
theorem norm_transversity_le_frag :
    ‖transversityOfSpinDensityC ρ h i z Q2‖ ≤ fragOfSpinDensityC ρ h i z Q2 :=
  (ρ h i z Q2).norm_transversity_le_f1

end Pointwise

/-! ### The assumption bundle and support -/

/-- **`D₁` satisfies `Assumptions` exactly when it has the support property.** The `nonneg` field
is discharged by `fragOfSpinDensityC_nonneg`, so the support postulate is the only content of the
bundle for a helicity-matrix family. -/
theorem assumptions_fragOfSpinDensityC_iff :
    Assumptions (fragOfSpinDensityC ρ) ↔
      ∀ h i z Q2, z < 0 ∨ 1 < z → fragOfSpinDensityC ρ h i z Q2 = 0 :=
  ⟨fun hD => hD.support, fun hs =>
    { support := hs
      nonneg := fun h i z Q2 _ _ => fragOfSpinDensityC_nonneg ρ h i z Q2 }⟩

variable {ρ}

/-- **Support inheritance for `G₁L`.** If `D₁` satisfies `Assumptions`, the longitudinal spin
transfer vanishes off the unit interval, by spin-transfer dominance
(`SpinDensityC.deltaQ_eq_zero_of_f1_eq_zero`). -/
theorem helicityFragOfSpinDensityC_eq_zero_of_not_mem_unitInterval
    (hD : Assumptions (fragOfSpinDensityC ρ)) :
    ∀ h i z Q2, z < 0 ∨ 1 < z → helicityFragOfSpinDensityC ρ h i z Q2 = 0 :=
  fun h i z Q2 hz => (ρ h i z Q2).deltaQ_eq_zero_of_f1_eq_zero (hD.support h i z Q2 hz)

/-- **Support inheritance for `H₁`.** If `D₁` satisfies `Assumptions`, the transverse spin
transfer vanishes off the unit interval, by `SpinDensityC.transversity_eq_zero_of_f1_eq_zero`. -/
theorem transversityOfSpinDensityC_eq_zero_of_not_mem_unitInterval
    (hD : Assumptions (fragOfSpinDensityC ρ)) :
    ∀ h i z Q2, z < 0 ∨ 1 < z → transversityOfSpinDensityC ρ h i z Q2 = 0 :=
  fun h i z Q2 hz => (ρ h i z Q2).transversity_eq_zero_of_f1_eq_zero (hD.support h i z Q2 hz)

/-! ### Moments -/

/-- **The first moment of the longitudinal spin transfer is bounded by one.** Under the momentum
sum rule for `D₁`, the first `z`-moment of `G₁L` of each hadron species lies in `[-1, 1]`: by
spin-transfer dominance it is an instance of `MomentumSumRuleAt.abs_zMoment_one_le_one`, the first
moment of `G₁L` being dominated by that of `D₁`, which is at most the total momentum of the
fragmenting parton. -/
theorem MomentumSumRuleAt.abs_zMoment_one_helicityFrag_le_one [Fintype Hadron]
    {Q2 : ℝ} (hsum : MomentumSumRuleAt (fragOfSpinDensityC ρ) Q2) (h : Hadron) (i : Flavor) :
    |zMoment (helicityFragOfSpinDensityC ρ) 1 h i Q2| ≤ 1 :=
  hsum.abs_zMoment_one_le_one (fun h' z _ => abs_helicityFrag_le_frag ρ h' i z Q2) h

/-- **The first moment of the modulus of the transverse spin transfer is bounded by one.** Under
the momentum sum rule for `D₁`, the first `z`-moment of `‖H₁‖` of each hadron species is at most
one: by `norm_transversity_le_frag` it is an instance of `MomentumSumRuleAt.abs_zMoment_one_le_one`,
`‖H₁‖` being non-negative. -/
theorem MomentumSumRuleAt.zMoment_one_normTransversityFrag_le_one [Fintype Hadron]
    {Q2 : ℝ} (hsum : MomentumSumRuleAt (fragOfSpinDensityC ρ) Q2) (h : Hadron) (i : Flavor) :
    zMoment (normTransversityFragOfSpinDensityC ρ) 1 h i Q2 ≤ 1 :=
  le_of_abs_le (hsum.abs_zMoment_one_le_one (fun h' z _ => by
    rw [normTransversityFragOfSpinDensityC_apply, abs_norm]
    exact norm_transversity_le_frag ρ h' i z Q2) h)

end Fragmentation
end Particles
end EpsilonEridani
