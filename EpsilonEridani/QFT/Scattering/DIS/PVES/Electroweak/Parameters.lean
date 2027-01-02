/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!

# PVES Electroweak Parameters

This module defines electroweak parameter and effective neutral-current coupling
interfaces used by parity-violating electron scattering (PVES) contracts, together with the
left- and right-handed couplings `g_L = (g_V + g_A) / 2` and `g_R = (g_V - g_A) / 2` of a
vector/axial coupling pair. The pair `VectorAxialCouplings` describes a generic vertex
`γ^μ (g_V - g_A γ⁵)`, used for both the neutral- and the charged-current couplings. With the
beam-helicity sign `helicitySign`, the coupling of a massless fermion of definite helicity is
`VectorAxialCouplings.helicityCoupling`, `g_V - λ g_A`, which is `2 g_R` for a
right-handed and `2 g_L` for a left-handed fermion. The charge-conjugate pair
`VectorAxialCouplings.chargeConj`, `(-g_V, g_A)`, is the vertex seen by the antiparticle, and the
parity-conjugate pair `VectorAxialCouplings.parityConj`, `(g_V, -g_A)`, is the parity-reflected
vertex, which couples helicity `λ` as the original couples `-λ`.

It also defines the neutral-current couplings of an arbitrary fermion as functions of its quantum
numbers: `chiralCoupling t3 q s2 = T³ - Q sin²θ_W` is the `Z` coupling of a chiral field, and
`VectorAxialCouplings.ofQuantumNumbers t3 q s2` is the pair
`g_V = T³ - 2 Q sin²θ_W`, `g_A = T³` of a fermion whose left-handed component has weak-isospin
third component `t3`, whose right-handed component is a singlet, and whose electric charge is `q`.
Its chiral couplings are `chiralCoupling t3 q s2` and `-Q sin²θ_W`, the value
`chiralCoupling 0 q s2` of a singlet (`VectorAxialCouplings.ofQuantumNumbers_gL`,
`VectorAxialCouplings.ofQuantumNumbers_gR`), and
`VectorAxialCouplings.eq_ofQuantumNumbers_iff` characterises it by these two values.

`zPhotonRatio` is the tree-level ratio `η = G_F M_Z² / (2 √2 π α) · Q² / (Q² + M_Z²)` of `Z` to
photon exchange in the normalisation of these couplings. For parameters that satisfy the tree-level
relations, with nonzero `SU(2)` coupling `g` and nonzero `M_W`, its value at `α = e² / (4π)` and
`G_F = √2 g² / (8 M_W²)` is `Q² / (4 sin²θ_W cos²θ_W (Q² + M_Z²))`
(`zPhotonRatio_eq_one_div_four_mul_sin2ThetaW_mul_cos2ThetaW_mul`).

-/

@[expose] public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace PVES
namespace Electroweak

/-- Core electroweak parameter record used by PVES interfaces. -/
structure Parameters where
  /-- SU(2) weak-isospin coupling. -/
  gSU2 : ℝ
  /-- U(1) hypercharge coupling. -/
  gU1 : ℝ
  /-- Electromagnetic coupling. -/
  electricCharge : ℝ
  /-- Weak-mixing input usually denoted `sin^2(theta_W)`. -/
  sin2ThetaW : ℝ
  /-- Z-boson mass parameter. -/
  mZ : ℝ
  /-- W-boson mass parameter. -/
  mW : ℝ

/-- The beam-helicity sign `λ` of a polarized-beam label: `helicitySign true = 1` for a
right-handed beam and `helicitySign false = -1` for a left-handed one. -/
@[no_expose] def helicitySign (h : Bool) : ℝ :=
  if h then 1 else -1

/-- A right-handed beam has helicity sign `1`. -/
@[simp] lemma helicitySign_true : helicitySign true = 1 := by simp [helicitySign]

/-- A left-handed beam has helicity sign `-1`. -/
@[simp] lemma helicitySign_false : helicitySign false = -1 := by simp [helicitySign]

/-- The helicity sign squares to `1`. -/
@[simp] lemma helicitySign_sq (h : Bool) : helicitySign h ^ 2 = 1 := by
  by_cases hh : h
  · simp [helicitySign, hh]
  · simp [helicitySign, hh]

/-- Reversing the helicity label negates the helicity sign. -/
@[simp] lemma helicitySign_not (h : Bool) : helicitySign (!h) = -helicitySign h := by
  cases h <;> simp

/-- A vector/axial coupling pair `(g_V, g_A)` of one fermion species, describing the vertex
`γ^μ (g_V - g_A γ⁵)`. The pair is channel-neutral: it carries the effective neutral-current (`Z`)
couplings of a fermion, and also the charged-current (`W`) vertex of a lepton, `(1, 1)`, or of an
antilepton, `(-1, 1)`. -/
@[ext]
structure VectorAxialCouplings where
  /-- Vector coupling. -/
  gV : ℝ
  /-- Axial coupling. -/
  gA : ℝ

namespace VectorAxialCouplings

variable (c d : VectorAxialCouplings)

/-- The left-handed coupling `g_L = (g_V + g_A) / 2`. -/
@[no_expose] def gL : ℝ := (c.gV + c.gA) / 2

/-- The right-handed coupling `g_R = (g_V - g_A) / 2`. -/
@[no_expose] def gR : ℝ := (c.gV - c.gA) / 2

/-- The left-handed coupling unfolded. -/
theorem gL_def : c.gL = (c.gV + c.gA) / 2 :=
  (rfl)

/-- The right-handed coupling unfolded. -/
theorem gR_def : c.gR = (c.gV - c.gA) / 2 :=
  (rfl)

/-- The vector coupling is the sum of the chiral couplings, `g_V = g_L + g_R`. -/
@[simp]
theorem gL_add_gR : c.gL + c.gR = c.gV := by
  rw [gL_def, gR_def]
  ring

/-- The axial coupling is the difference of the chiral couplings, `g_A = g_L - g_R`. -/
@[simp]
theorem gL_sub_gR : c.gL - c.gR = c.gA := by
  rw [gL_def, gR_def]
  ring

variable {c d} in
/-- A vector/axial coupling pair is determined by its two chiral couplings. -/
theorem ext_gL_gR (hL : c.gL = d.gL) (hR : c.gR = d.gR) : c = d := by
  have hV : c.gV = d.gV := by rw [← gL_add_gR c, ← gL_add_gR d, hL, hR]
  have hA : c.gA = d.gA := by rw [← gL_sub_gR c, ← gL_sub_gR d, hL, hR]
  obtain ⟨cV, cA⟩ := c
  obtain ⟨dV, dA⟩ := d
  rw [mk.injEq]
  exact ⟨hV, hA⟩

variable {c d} in
/-- Two vector/axial coupling pairs are equal exactly when their chiral couplings agree. -/
theorem ext_gL_gR_iff : c = d ↔ c.gL = d.gL ∧ c.gR = d.gR :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ext_gL_gR h.1 h.2⟩

/-- The coupling `g_V - λ g_A` of a massless fermion of helicity `λ = helicitySign h`: the
vertex `γ^μ (g_V - g_A γ⁵)` acting on its single chiral component, whose chirality equals its
helicity. It is `2 g_R` for `h = true` and `2 g_L` for `h = false`. -/
@[no_expose] def helicityCoupling (h : Bool) : ℝ := c.gV - helicitySign h * c.gA

/-- The helicity coupling unfolded. -/
theorem helicityCoupling_def (h : Bool) :
    c.helicityCoupling h = c.gV - helicitySign h * c.gA :=
  (rfl)

/-- The square of the helicity coupling: `(g_V - λ g_A)² = g_V² + g_A² - 2 λ g_V g_A`, since
`λ² = 1`. -/
theorem helicityCoupling_sq (h : Bool) :
    c.helicityCoupling h ^ 2 = c.gV ^ 2 + c.gA ^ 2 - 2 * helicitySign h * c.gV * c.gA := by
  rw [helicityCoupling_def, sub_sq, mul_pow, helicitySign_sq]
  ring

/-- A right-handed fermion couples through the vertex with `2 g_R`. -/
@[simp]
theorem helicityCoupling_true : c.helicityCoupling true = 2 * c.gR := by
  rw [helicityCoupling_def, gR_def, helicitySign_true]
  ring

/-- A left-handed fermion couples through the vertex with `2 g_L`. -/
@[simp]
theorem helicityCoupling_false : c.helicityCoupling false = 2 * c.gL := by
  rw [helicityCoupling_def, gL_def, helicitySign_false]
  ring

/-- The charge-conjugate coupling pair `(-g_V, g_A)`: the vertex `γ^μ (g_V - g_A γ⁵)` as seen by
the antiparticle of the fermion it couples. -/
@[no_expose] def chargeConj : VectorAxialCouplings := ⟨-c.gV, c.gA⟩

/-- The charge-conjugate pair has the opposite vector coupling. -/
@[simp]
theorem chargeConj_gV : c.chargeConj.gV = -c.gV :=
  (rfl)

/-- The charge-conjugate pair has the same axial coupling. -/
@[simp]
theorem chargeConj_gA : c.chargeConj.gA = c.gA :=
  (rfl)

/-- The charge-conjugate pair has left-handed coupling `-g_R`. -/
@[simp]
theorem chargeConj_gL : c.chargeConj.gL = -c.gR := by
  rw [gL_def, gR_def, chargeConj_gV, chargeConj_gA]
  ring

/-- The charge-conjugate pair has right-handed coupling `-g_L`. -/
@[simp]
theorem chargeConj_gR : c.chargeConj.gR = -c.gL := by
  rw [gL_def, gR_def, chargeConj_gV, chargeConj_gA]
  ring

/-- Charge conjugation of coupling pairs is an involution. -/
@[simp]
theorem chargeConj_chargeConj : c.chargeConj.chargeConj = c := by
  ext <;> simp

/-- The charge-conjugate vertex couples a fermion of helicity `λ` with the opposite of the coupling
of the original vertex at helicity `-λ`: `-g_V - λ g_A = -(g_V + λ g_A)`. -/
@[simp]
theorem helicityCoupling_chargeConj (h : Bool) :
    c.chargeConj.helicityCoupling h = -c.helicityCoupling (!h) := by
  rw [helicityCoupling_def, helicityCoupling_def, chargeConj_gV, chargeConj_gA, helicitySign_not]
  ring

/-- The parity-conjugate coupling pair `(g_V, -g_A)`: the vertex `γ^μ (g_V - g_A γ⁵)` reflected
by parity, which preserves the vector current and reverses the sign of the axial current. -/
@[no_expose] def parityConj : VectorAxialCouplings := ⟨c.gV, -c.gA⟩

/-- The parity-conjugate pair has the same vector coupling. -/
@[simp]
theorem parityConj_gV : c.parityConj.gV = c.gV :=
  (rfl)

/-- The parity-conjugate pair has the opposite axial coupling. -/
@[simp]
theorem parityConj_gA : c.parityConj.gA = -c.gA :=
  (rfl)

/-- The parity-conjugate pair exchanges the chiral couplings: its left-handed coupling is `g_R`. -/
@[simp]
theorem parityConj_gL : c.parityConj.gL = c.gR := by
  rw [gL_def, gR_def, parityConj_gV, parityConj_gA]
  ring

/-- The parity-conjugate pair exchanges the chiral couplings: its right-handed coupling is
`g_L`. -/
@[simp]
theorem parityConj_gR : c.parityConj.gR = c.gL := by
  rw [gL_def, gR_def, parityConj_gV, parityConj_gA]
  ring

/-- Parity conjugation of coupling pairs is an involution. -/
@[simp]
theorem parityConj_parityConj : c.parityConj.parityConj = c := by
  ext <;> simp

/-- A coupling pair is parity-invariant exactly when its axial coupling vanishes. -/
theorem parityConj_eq_self_iff : c.parityConj = c ↔ c.gA = 0 := by
  rw [VectorAxialCouplings.ext_iff, parityConj_gV, parityConj_gA]
  grind

/-- The parity-conjugate vertex couples a fermion of helicity `λ` as the original vertex couples
one of helicity `-λ`: `g_V + λ g_A`. -/
@[simp]
theorem helicityCoupling_parityConj (h : Bool) :
    c.parityConj.helicityCoupling h = c.helicityCoupling (!h) := by
  rw [helicityCoupling_def, helicityCoupling_def, parityConj_gV, parityConj_gA, helicitySign_not]
  ring

end VectorAxialCouplings

/-- Effective neutral-current coupling bundle used in PVES channels. -/
structure NeutralCurrentCouplings where
  /-- Electron couplings `(gV^e, gA^e)`. -/
  electron : VectorAxialCouplings
  /-- Up-type quark couplings `(gV^u, gA^u)`. -/
  upType : VectorAxialCouplings
  /-- Down-type quark couplings `(gV^d, gA^d)`. -/
  downType : VectorAxialCouplings

/-- Tree-level weak-mixing relation contract. -/
def weakMixingConsistency (P : Parameters) : Prop :=
  P.sin2ThetaW * (P.gSU2 ^ 2 + P.gU1 ^ 2) = P.gU1 ^ 2

/-- Electromagnetic coupling relation contract. -/
def electricChargeConsistency (P : Parameters) : Prop :=
  P.electricCharge ^ 2 * (P.gSU2 ^ 2 + P.gU1 ^ 2) = P.gSU2 ^ 2 * P.gU1 ^ 2

/-- Tree-level mass-ratio relation contract. -/
def weakMassRatioConsistency (P : Parameters) : Prop :=
  P.mW ^ 2 = P.mZ ^ 2 * (1 - P.sin2ThetaW)

/-- Assumption bundle collecting electroweak consistency contracts. -/
structure ConsistencyAssumptions (P : Parameters) : Prop where
  /-- Weak-mixing relation holds. -/
  weakMixing : weakMixingConsistency P
  /-- Electric-charge relation holds. -/
  electricCharge : electricChargeConsistency P
  /-- Tree-level mass ratio relation holds. -/
  weakMassRatio : weakMassRatioConsistency P

lemma weakMixingConsistency_of_assumptions
    (P : Parameters) (h : ConsistencyAssumptions P) :
    weakMixingConsistency P :=
  h.weakMixing

lemma electricChargeConsistency_of_assumptions
    (P : Parameters) (h : ConsistencyAssumptions P) :
    electricChargeConsistency P :=
  h.electricCharge

lemma weakMassRatioConsistency_of_assumptions
    (P : Parameters) (h : ConsistencyAssumptions P) :
    weakMassRatioConsistency P :=
  h.weakMassRatio

/-!

## `ConsistencyAssumptions` is not a placeholder bundle

Each of the three fields is a polynomial equation between named fields of `Parameters`, not a
`Prop` variable, so none can be discharged by instantiating it with `True`. The two witnesses
below make that concrete, which is the test a placeholder cannot pass: one parameter set
satisfies the bundle and another fails it, so the bundle separates parameter sets.

Note what the satisfying witness costs. `unitCouplingParameters` has `gU1 = 0` — no
hypercharge coupling, hence `sin²θ_W = 0` and `electricCharge = 0`. That is forced: the
weak-mixing contract sends `sin²θ_W = g'²/(g² + g'²)`, and the charge contract then needs
`e² = g² sin²θ_W`, so a witness with all couplings rational and non-zero does not exist over
`ℚ` in general. The bundle is therefore satisfiable but tightly constrained, which is the
expected behaviour of a tree-level relation set and not a defect.

-/

/-- A parameter set satisfying all three tree-level contracts. It is degenerate — no
hypercharge coupling, hence vanishing weak mixing and vanishing electric charge — but it is a
genuine inhabitant, so `ConsistencyAssumptions` is not empty. -/
def unitCouplingParameters : Parameters where
  gSU2 := 1
  gU1 := 0
  electricCharge := 0
  sin2ThetaW := 0
  mZ := 1
  mW := 1

/-- `ConsistencyAssumptions` is inhabited. -/
lemma unitCouplingConsistency : ConsistencyAssumptions unitCouplingParameters where
  weakMixing := by norm_num [weakMixingConsistency, unitCouplingParameters]
  electricCharge := by norm_num [electricChargeConsistency, unitCouplingParameters]
  weakMassRatio := by norm_num [weakMassRatioConsistency, unitCouplingParameters]

/-- A parameter set with every entry equal to `1`. -/
def allOnesParameters : Parameters where
  gSU2 := 1
  gU1 := 1
  electricCharge := 1
  sin2ThetaW := 1
  mZ := 1
  mW := 1

/-- **`ConsistencyAssumptions` can fail.** At all couplings equal to `1` the weak-mixing
contract demands `1 * (1 + 1) = 1`. A bundle whose fields were `Prop` placeholders could not
be refuted by any parameter set; this one can be, so its three fields carry content. -/
lemma not_consistencyAssumptions_allOnes : ¬ ConsistencyAssumptions allOnesParameters := by
  intro h
  have hMix : weakMixingConsistency allOnesParameters := h.weakMixing
  norm_num [weakMixingConsistency, allOnesParameters] at hMix

/-!

## Consequences of the tree-level relations

The three contracts above are not independent of the quantities a PVES analysis reports.
The lemmas in this section derive the standard tree-level identities from them, so that a
downstream module can use the identity rather than assume it.

-/

/-- Weak-mixing cosine squared, `cos^2(theta_W) = 1 - sin^2(theta_W)`. -/
def cos2ThetaW (P : Parameters) : ℝ :=
  1 - P.sin2ThetaW

/-- Companion of `weakMixingConsistency`: `cos^2(theta_W) (g^2 + g'^2) = g^2`. -/
lemma cos2ThetaW_mul_couplingSq (P : Parameters) (h : weakMixingConsistency P) :
    cos2ThetaW P * (P.gSU2 ^ 2 + P.gU1 ^ 2) = P.gSU2 ^ 2 := by
  have hMix : P.sin2ThetaW * (P.gSU2 ^ 2 + P.gU1 ^ 2) = P.gU1 ^ 2 := h
  have hExpand : cos2ThetaW P * (P.gSU2 ^ 2 + P.gU1 ^ 2)
      = (P.gSU2 ^ 2 + P.gU1 ^ 2) - P.sin2ThetaW * (P.gSU2 ^ 2 + P.gU1 ^ 2) := by
    unfold cos2ThetaW
    ring
  rw [hExpand, hMix]
  ring

/-- Tree-level relation `e^2 = g^2 sin^2(theta_W)`, derived from the weak-mixing and
electric-charge contracts.  Both hypotheses are used, and the nondegeneracy
`g^2 + g'^2 ≠ 0` cannot be dropped: at `g = g' = 0` the two contracts hold for every value
of `electricCharge`. -/
lemma electricCharge_sq_eq_gSU2_sq_mul_sin2ThetaW (P : Parameters)
    (hMix : weakMixingConsistency P) (hEM : electricChargeConsistency P)
    (hNe : P.gSU2 ^ 2 + P.gU1 ^ 2 ≠ 0) :
    P.electricCharge ^ 2 = P.gSU2 ^ 2 * P.sin2ThetaW := by
  have hA : P.sin2ThetaW * (P.gSU2 ^ 2 + P.gU1 ^ 2) = P.gU1 ^ 2 := hMix
  have hB : P.electricCharge ^ 2 * (P.gSU2 ^ 2 + P.gU1 ^ 2) = P.gSU2 ^ 2 * P.gU1 ^ 2 := hEM
  have key : (P.electricCharge ^ 2 - P.gSU2 ^ 2 * P.sin2ThetaW) * (P.gSU2 ^ 2 + P.gU1 ^ 2)
      = 0 := by
    have hExpand : (P.electricCharge ^ 2 - P.gSU2 ^ 2 * P.sin2ThetaW)
          * (P.gSU2 ^ 2 + P.gU1 ^ 2)
        = P.electricCharge ^ 2 * (P.gSU2 ^ 2 + P.gU1 ^ 2)
            - P.gSU2 ^ 2 * (P.sin2ThetaW * (P.gSU2 ^ 2 + P.gU1 ^ 2)) := by
      ring
    rw [hExpand, hA, hB]
    ring
  rcases mul_eq_zero.mp key with hZero | hNeZero
  · linarith
  · exact absurd hNeZero hNe

/-- The on-shell `rho` parameter, `rho = m_W^2 / (m_Z^2 cos^2(theta_W))`. -/
def rhoParameter (P : Parameters) : ℝ :=
  P.mW ^ 2 / (P.mZ ^ 2 * cos2ThetaW P)

/-- The tree-level mass relation `m_W^2 = m_Z^2 cos^2(theta_W)`: the mass-ratio contract in terms
of `cos2ThetaW`. -/
lemma mW_sq_eq_mZ_sq_mul_cos2ThetaW {P : Parameters} (h : weakMassRatioConsistency P) :
    P.mW ^ 2 = P.mZ ^ 2 * cos2ThetaW P := by
  rw [weakMassRatioConsistency] at h
  rw [cos2ThetaW, h]

/-- The mass-ratio contract of `ConsistencyAssumptions` is exactly the tree-level statement
`rho = 1`.  Recording this makes visible that `Parameters` describes a tree-level, on-shell
parameter set: it cannot represent `rho ≠ 1` and therefore cannot carry the electroweak
radiative corrections that current PVES analyses apply. -/
lemma rhoParameter_eq_one_of_weakMassRatio (P : Parameters)
    (h : weakMassRatioConsistency P) (hNe : P.mZ ^ 2 * cos2ThetaW P ≠ 0) :
    rhoParameter P = 1 := by
  rw [rhoParameter, mW_sq_eq_mZ_sq_mul_cos2ThetaW h, div_self hNe]

/-- Converse of `rhoParameter_eq_one_of_weakMassRatio`. -/
lemma weakMassRatioConsistency_of_rhoParameter_eq_one (P : Parameters)
    (hNe : P.mZ ^ 2 * cos2ThetaW P ≠ 0) (h : rhoParameter P = 1) :
    weakMassRatioConsistency P :=
  (div_eq_one_iff_eq hNe).mp h

/-- On-shell reading of the weak-mixing angle, `sin^2(theta_W) = 1 - m_W^2 / m_Z^2`. -/
lemma sin2ThetaW_eq_one_sub_massSqRatio (P : Parameters)
    (h : weakMassRatioConsistency P) (hZ : P.mZ ^ 2 ≠ 0) :
    P.sin2ThetaW = 1 - P.mW ^ 2 / P.mZ ^ 2 := by
  have hEq : P.mW ^ 2 = P.mZ ^ 2 * (1 - P.sin2ThetaW) := h
  have hdiv : P.mW ^ 2 / P.mZ ^ 2 = 1 - P.sin2ThetaW := by
    rw [hEq]
    exact mul_div_cancel_left₀ _ hZ
  rw [hdiv]
  ring

/-- Under the tree-level mass relation `M_W² = M_Z² cos²θ_W`, a non-zero `W` mass forces a
non-zero `Z` mass. -/
lemma mZ_ne_zero_of_weakMassRatioConsistency {P : Parameters}
    (hmass : weakMassRatioConsistency P) (hW : P.mW ≠ 0) : P.mZ ≠ 0 := by
  rintro hZ
  have h : P.mW ^ 2 = P.mZ ^ 2 * (1 - P.sin2ThetaW) := hmass
  rw [hZ] at h
  exact hW (pow_eq_zero_iff two_ne_zero |>.mp (by simpa using h))

/-!

## The tree-level ratio of `Z` to photon exchange

-/

/-- The tree-level ratio of the `Z`-exchange to the photon-exchange propagator-and-coupling factor,
`η = G_F M_Z² / (2 √2 π α) · Q² / (Q² + M_Z²)`, for `Z` couplings in the normalisation
`g_V = T³ - 2 Q sin²θ_W`, `g_A = T³`. -/
@[no_expose] def zPhotonRatio (α GF mZ Q2 : ℝ) : ℝ :=
  GF * mZ ^ 2 / (2 * √2 * Real.pi * α) * (Q2 / (Q2 + mZ ^ 2))

/-- The tree-level `Z`-to-photon ratio unfolded. -/
theorem zPhotonRatio_def (α GF mZ Q2 : ℝ) :
    zPhotonRatio α GF mZ Q2 = GF * mZ ^ 2 / (2 * √2 * Real.pi * α) * (Q2 / (Q2 + mZ ^ 2)) :=
  (rfl)

/-- The `Z`-to-photon ratio vanishes at zero momentum transfer. -/
@[simp]
theorem zPhotonRatio_Q2_zero (α GF mZ : ℝ) : zPhotonRatio α GF mZ 0 = 0 := by
  simp [zPhotonRatio_def]

/-- At `α = 0` the `Z`-to-photon ratio is `0` under the totalised division. -/
@[simp]
theorem zPhotonRatio_alpha_zero (GF mZ Q2 : ℝ) : zPhotonRatio 0 GF mZ Q2 = 0 := by
  simp [zPhotonRatio_def]

/-- **The fine-structure constant cancels from pure-`Z` exchange.** For nonzero `α` and `Q²`, the
photon-exchange factor `2π α² / Q⁴` times the square of the `Z`-to-photon ratio is
`G_F² / (4π) (M_Z² / (M_Z² + Q²))²`. -/
theorem two_mul_pi_mul_sq_div_sq_mul_zPhotonRatio_sq (α GF mZ Q2 : ℝ) (hα : α ≠ 0) (hQ : Q2 ≠ 0) :
    2 * Real.pi * α ^ 2 / Q2 ^ 2 * zPhotonRatio α GF mZ Q2 ^ 2 =
      GF ^ 2 / (4 * Real.pi) * (mZ ^ 2 / (mZ ^ 2 + Q2)) ^ 2 := by
  rw [zPhotonRatio_def, add_comm Q2]
  simp only [mul_pow, div_pow, Real.sq_sqrt (zero_le_two (α := ℝ))]
  field_simp
  ring

/-- **The `Z`-to-photon ratio in the mixing angle.** Let the parameters satisfy the tree-level
relations, with nonzero `SU(2)` coupling `g` and nonzero `M_W`. At `α = e² / (4π)` and
`G_F = √2 g² / (8 M_W²)` the ratio is `Q² / (4 sin²θ_W cos²θ_W (Q² + M_Z²))`. At `sin²θ_W = 0` the
electric charge vanishes, and both sides are `0` under the totalised division. -/
theorem zPhotonRatio_eq_one_div_four_mul_sin2ThetaW_mul_cos2ThetaW_mul {P : Parameters}
    (hP : ConsistencyAssumptions P) (hg : P.gSU2 ≠ 0) (hW : P.mW ≠ 0) (Q2 : ℝ) :
    zPhotonRatio (P.electricCharge ^ 2 / (4 * Real.pi)) (√2 * P.gSU2 ^ 2 / (8 * P.mW ^ 2)) P.mZ Q2 =
      1 / (4 * P.sin2ThetaW * cos2ThetaW P) * (Q2 / (Q2 + P.mZ ^ 2)) := by
  have he : P.electricCharge ^ 2 = P.gSU2 ^ 2 * P.sin2ThetaW :=
    electricCharge_sq_eq_gSU2_sq_mul_sin2ThetaW P hP.weakMixing hP.electricCharge (by positivity)
  have hm := mW_sq_eq_mZ_sq_mul_cos2ThetaW hP.weakMassRatio
  have hZc : P.mZ ^ 2 * cos2ThetaW P ≠ 0 := hm ▸ pow_ne_zero 2 hW
  have hZ : P.mZ ≠ 0 := by simpa using left_ne_zero_of_mul hZc
  have hc : cos2ThetaW P ≠ 0 := right_ne_zero_of_mul hZc
  rw [he, hm]
  by_cases hs : P.sin2ThetaW = 0
  · simp [hs]
  rw [zPhotonRatio_def]
  congr 1
  field_simp
  norm_num

/-!

## Tree-level couplings

Conventions follow the Particle Data Group review of the electroweak model:
`g_V^f = T_3^f - 2 Q_f sin^2(theta_W)` and `g_A^f = T_3^f`.

-/

/-- The neutral-current coupling `T³ - Q sin²θ_W` of a chiral fermion field with weak-isospin
third component `t3` and electric charge `q`, at `sin²θ_W = s2`. It is the charge with which the
field couples to the `Z` boson, in units of `g / cos θ_W`; a weak-isospin singlet has `t3 = 0`. -/
@[no_expose] def chiralCoupling (t3 q s2 : ℝ) : ℝ := t3 - q * s2

/-- The chiral coupling unfolded. -/
theorem chiralCoupling_def (t3 q s2 : ℝ) : chiralCoupling t3 q s2 = t3 - q * s2 :=
  (rfl)

/-- A weak-isospin singlet of charge `q` couples to the `Z` boson with `-Q sin²θ_W`. -/
@[simp]
theorem chiralCoupling_isospin_zero (q s2 : ℝ) : chiralCoupling 0 q s2 = -(q * s2) := by
  rw [chiralCoupling_def, zero_sub]

/-- An electrically neutral field couples to the `Z` boson with its weak isospin `T³`. -/
@[simp]
theorem chiralCoupling_charge_zero (t3 s2 : ℝ) : chiralCoupling t3 0 s2 = t3 := by
  rw [chiralCoupling_def, zero_mul, sub_zero]

namespace VectorAxialCouplings

/-- The neutral-current couplings `g_V = T³ - 2 Q sin²θ_W` and `g_A = T³` of a fermion whose
left-handed component has weak-isospin third component `t3`, whose right-handed component is a
weak-isospin singlet, and whose electric charge is `q`, at `sin²θ_W = s2`. The normalisation is
that of the Particle Data Group: the `Z` vertex is `-i (g / (2 cos θ_W)) γ^μ (g_V - g_A γ⁵)`. -/
@[no_expose] def ofQuantumNumbers (t3 q s2 : ℝ) : VectorAxialCouplings where
  gV := t3 - 2 * q * s2
  gA := t3

/-- The vector coupling `g_V = T³ - 2 Q sin²θ_W`. -/
@[simp]
theorem ofQuantumNumbers_gV (t3 q s2 : ℝ) : (ofQuantumNumbers t3 q s2).gV = t3 - 2 * q * s2 :=
  (rfl)

/-- The axial coupling `g_A = T³`. -/
@[simp]
theorem ofQuantumNumbers_gA (t3 q s2 : ℝ) : (ofQuantumNumbers t3 q s2).gA = t3 :=
  (rfl)

/-- The left-handed coupling of `ofQuantumNumbers t3 q s2` is the `Z` coupling of a field with
weak-isospin third component `t3` and charge `q`. -/
@[simp]
theorem ofQuantumNumbers_gL (t3 q s2 : ℝ) :
    (ofQuantumNumbers t3 q s2).gL = chiralCoupling t3 q s2 := by
  rw [gL_def, ofQuantumNumbers_gV, ofQuantumNumbers_gA, chiralCoupling_def]
  ring

/-- The right-handed coupling of `ofQuantumNumbers t3 q s2` is `-Q sin²θ_W`, the `Z` coupling
`chiralCoupling 0 q s2` of a weak-isospin singlet of charge `q` (`chiralCoupling_isospin_zero`). -/
@[simp]
theorem ofQuantumNumbers_gR (t3 q s2 : ℝ) : (ofQuantumNumbers t3 q s2).gR = -(q * s2) := by
  rw [gR_def, ofQuantumNumbers_gV, ofQuantumNumbers_gA]
  ring

/-- A vector/axial coupling pair is that of the quantum numbers `(t3, q)` exactly when its
left-handed coupling is the `Z` coupling of a field with these quantum numbers and its
right-handed coupling is `-Q sin²θ_W`, the `Z` coupling of a singlet of the same charge. -/
theorem eq_ofQuantumNumbers_iff {c : VectorAxialCouplings} {t3 q s2 : ℝ} :
    c = ofQuantumNumbers t3 q s2 ↔ c.gL = chiralCoupling t3 q s2 ∧ c.gR = -(q * s2) := by
  rw [ext_gL_gR_iff, ofQuantumNumbers_gL, ofQuantumNumbers_gR]

/-- An electrically neutral fermion couples to the `Z` only through its left-handed component:
its vector and axial couplings both equal `T³`, whatever the value of `sin²θ_W`. -/
theorem ofQuantumNumbers_charge_zero (t3 s2 : ℝ) :
    ofQuantumNumbers t3 0 s2 = { gV := t3, gA := t3 } := by
  rw [ofQuantumNumbers]
  simp

end VectorAxialCouplings

/-- Standard-model tree-level neutral-current couplings at a given `sin^2(theta_W)`. -/
@[no_expose] def smTreeLevelCouplings (s2 : ℝ) : NeutralCurrentCouplings where
  electron := { gV := -1 / 2 + 2 * s2, gA := -1 / 2 }
  upType := { gV := 1 / 2 - 4 / 3 * s2, gA := 1 / 2 }
  downType := { gV := -1 / 2 + 2 / 3 * s2, gA := -1 / 2 }

/-- The tabulated electron couplings: `g_V^e = -1/2 + 2 sin²θ_W` and `g_A^e = -1/2`. -/
@[simp]
theorem smTreeLevelCouplings_electron (s2 : ℝ) :
    (smTreeLevelCouplings s2).electron = { gV := -1 / 2 + 2 * s2, gA := -1 / 2 } :=
  (rfl)

/-- The tabulated up-quark couplings: `g_V^u = 1/2 - (4/3) sin²θ_W` and `g_A^u = 1/2`. -/
@[simp]
theorem smTreeLevelCouplings_upType (s2 : ℝ) :
    (smTreeLevelCouplings s2).upType = { gV := 1 / 2 - 4 / 3 * s2, gA := 1 / 2 } :=
  (rfl)

/-- The tabulated down-quark couplings: `g_V^d = -1/2 + (2/3) sin²θ_W` and `g_A^d = -1/2`. -/
@[simp]
theorem smTreeLevelCouplings_downType (s2 : ℝ) :
    (smTreeLevelCouplings s2).downType = { gV := -1 / 2 + 2 / 3 * s2, gA := -1 / 2 } :=
  (rfl)

/-- The electron's tree-level vector coupling `g_V^e = -1/2 + 2 sin²θ_W` vanishes exactly at
`sin²θ_W = 1/4`. -/
lemma electron_gV_eq_zero_iff (s2 : ℝ) :
    (smTreeLevelCouplings s2).electron.gV = 0 ↔ s2 = 1 / 4 := by
  simp only [smTreeLevelCouplings_electron]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-- Full effective electroweak model used by PVES interfaces.

Standard-model compatibility is carried by `consistency`, i.e. by the three tree-level
relations of `ConsistencyAssumptions`, which are statements about `params`.

An earlier version of this structure carried instead a pair of fields

```
  smCompatible : Prop
  hSmCompatible : smCompatible
```

which asserts nothing: `smCompatible := True`, `hSmCompatible := trivial` satisfies it for
every choice of `params` and `couplings`, so the field name overstated its content. -/
structure EffectiveModel where
  /-- Electroweak parameters. -/
  params : Parameters
  /-- Effective neutral-current couplings for fermions. -/
  couplings : NeutralCurrentCouplings
  /-- The tree-level electroweak relations hold for `params`. -/
  consistency : ConsistencyAssumptions params

end Electroweak
end PVES
end DIS
end Scattering
end QFT
end EpsilonEridani
