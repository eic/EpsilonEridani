/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!

# QCD Core Interfaces

This module introduces a minimal QCD core for DIS factorization and evolution:

- color-factor bookkeeping,
- perturbative beta-function coefficients,
- running-coupling interfaces,
- asymptotic-freedom contracts,
- the supersymmetric point `C_F = C_A = 2 n_f T_F` of the color factors, where `β₀ = 3 C_A`.

The content is intentionally interface-first: physically meaningful assumptions are
explicitly separated from structural algebraic definitions.

## References

* Yu. L. Dokshitzer, *Calculation of the structure functions for deep inelastic scattering and
  e⁺e⁻ annihilation by perturbation theory in quantum chromodynamics*, Sov. Phys. JETP 46 (1977)
  641, for the supersymmetric point `C_F = C_A = 2 n_f T_F`.
* I. Antoniadis and E. G. Floratos, *On the evolution equations of supersymmetric QCD*, Nucl.
  Phys. B 191 (1981) 217, for the supersymmetric point and `β₀ = 3 C_A` there.

-/

@[expose] public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace QCD

/-- Group-level color invariants independent of active-flavor count. -/
structure ColorInvariants : Type where
  /-- Fundamental Casimir `C_F`. -/
  cF : ℝ
  /-- Adjoint Casimir `C_A`. -/
  cA : ℝ
  /-- Trace normalization `T_F`. -/
  tF : ℝ

/-- Typeclass exposing color invariants derived from an underlying gauge-group model. -/
class HasColorInvariants (G : Type) : Type where
  /-- Color invariants of the gauge group. -/
  invariants : ColorInvariants

/-- QCD color and flavor constants used by perturbative evolution formulas. -/
structure ColorFactors : Type where
  /-- Number of active quark flavors. -/
  nF : ℝ
  /-- Fundamental Casimir `C_F`. -/
  cF : ℝ
  /-- Adjoint Casimir `C_A`. -/
  cA : ℝ
  /-- Trace normalization `T_F`. -/
  tF : ℝ

/-- Build flavor-aware color factors from group-level color invariants. -/
def ColorInvariants.toColorFactors (inv : ColorInvariants) (nF : ℝ) : ColorFactors where
  nF := nF
  cF := inv.cF
  cA := inv.cA
  tF := inv.tF

/-- Build flavor-aware color factors from a gauge-group instance. -/
def colorFactorsOf (G : Type) [HasColorInvariants G] (nF : ℝ) : ColorFactors :=
  (HasColorInvariants.invariants (G := G)).toColorFactors nF

/-- SU(Nc)-inspired color-factor constructor used in practical interfaces. -/
def suNColorFactors (nC nF : ℝ) : ColorFactors where
  nF := nF
  cF := (nC ^ 2 - 1) / (2 * nC)
  cA := nC
  tF := 1 / 2

/-- Marker type for an `SU(Nc)` gauge-group model. -/
structure SUN (nC : ℝ) : Type

/-- `SU(Nc)` color invariants packaged as a typeclass instance. -/
instance instHasColorInvariantsSUN (nC : ℝ) : HasColorInvariants (SUN nC) where
  invariants := {
    cF := (nC ^ 2 - 1) / (2 * nC)
    cA := nC
    tF := 1 / 2
  }

/-- Compatibility lemma: `colorFactorsOf` reproduces the existing `SU(Nc)` constructor. -/
lemma colorFactorsOf_suN_eq (nC nF : ℝ) :
    colorFactorsOf (SUN nC) nF = suNColorFactors nC nF := by
  rfl

/-- One-loop QCD beta-function coefficient. -/
def beta0 (cf : ColorFactors) : ℝ :=
  (11 / 3) * cf.cA - (4 / 3) * cf.tF * cf.nF

/-- One-loop beta-function coefficient from group-level color invariants. -/
def beta0Of (G : Type) [HasColorInvariants G] (nF : ℝ) : ℝ :=
  beta0 (colorFactorsOf G nF)

/-- Two-loop QCD beta-function coefficient in the common color-factor basis. -/
def beta1 (cf : ColorFactors) : ℝ :=
  (34 / 3) * cf.cA ^ 2
    - (20 / 3) * cf.cA * cf.tF * cf.nF
    - 4 * cf.cF * cf.tF * cf.nF

/-- Two-loop beta-function coefficient from group-level color invariants. -/
def beta1Of (G : Type) [HasColorInvariants G] (nF : ℝ) : ℝ :=
  beta1 (colorFactorsOf G nF)

/-- Asymptotic-freedom criterion for the one-loop running. -/
def IsAsymptoticallyFree (cf : ColorFactors) : Prop :=
  0 < beta0 cf

/-- The supersymmetric point of the color factors, `C_F = C_A = 2 n_f T_F`. There the quarks
carry the color charge of the gluon, and the `n_f` flavors enter the gluon self-energy as a
single Majorana fermion in the adjoint representation does, as the gluino of `𝒩 = 1`
super-Yang–Mills theory does. It is not a point of QCD, where `C_F = 4/3` and `C_A = 3`. The
splitting kernels obey an extra relation there, which serves as a check on their
coefficients. -/
structure ColorFactors.IsSupersymmetric (cf : ColorFactors) : Prop where
  /-- The fundamental Casimir equals the adjoint one. -/
  cF_eq_cA : cf.cF = cf.cA
  /-- The flavors contribute `2 n_f T_F = C_A`, as one adjoint Majorana fermion. -/
  two_mul_nF_mul_tF_eq_cA : 2 * cf.nF * cf.tF = cf.cA

/-- The color factors of the supersymmetric point with `n_f` flavors of trace normalization
`T_F`: the common Casimir is `C_F = C_A = 2 n_f T_F`
(`isSupersymmetric_supersymmetricColorFactors`). -/
def supersymmetricColorFactors (nF tF : ℝ) : ColorFactors where
  nF := nF
  cF := 2 * nF * tF
  cA := 2 * nF * tF
  tF := tF

@[simp]
lemma supersymmetricColorFactors_nF (nF tF : ℝ) : (supersymmetricColorFactors nF tF).nF = nF :=
  (rfl)

@[simp]
lemma supersymmetricColorFactors_cF (nF tF : ℝ) :
    (supersymmetricColorFactors nF tF).cF = 2 * nF * tF :=
  (rfl)

@[simp]
lemma supersymmetricColorFactors_cA (nF tF : ℝ) :
    (supersymmetricColorFactors nF tF).cA = 2 * nF * tF :=
  (rfl)

@[simp]
lemma supersymmetricColorFactors_tF (nF tF : ℝ) : (supersymmetricColorFactors nF tF).tF = tF :=
  (rfl)

/-- `supersymmetricColorFactors nF tF` is a supersymmetric point, for every `n_f` and `T_F`. -/
lemma isSupersymmetric_supersymmetricColorFactors (nF tF : ℝ) :
    (supersymmetricColorFactors nF tF).IsSupersymmetric where
  cF_eq_cA := by rw [supersymmetricColorFactors_cF, supersymmetricColorFactors_cA]
  two_mul_nF_mul_tF_eq_cA := by
    rw [supersymmetricColorFactors_nF, supersymmetricColorFactors_tF,
      supersymmetricColorFactors_cA]

/-- Every supersymmetric point `cf` is `supersymmetricColorFactors cf.nF cf.tF`: its Casimirs are
both `2 n_f T_F`. -/
lemma ColorFactors.IsSupersymmetric.eq_supersymmetricColorFactors {cf : ColorFactors}
    (h : cf.IsSupersymmetric) : cf = supersymmetricColorFactors cf.nF cf.tF := by
  obtain ⟨nF, cF, cA, tF⟩ := cf
  obtain ⟨h₁, h₂⟩ := h
  dsimp only at h₁ h₂
  subst h₂ h₁
  rfl

/-- The supersymmetric points are exactly the color factors of the form
`supersymmetricColorFactors n_f T_F`. -/
lemma ColorFactors.isSupersymmetric_iff_eq_supersymmetricColorFactors {cf : ColorFactors} :
    cf.IsSupersymmetric ↔ cf = supersymmetricColorFactors cf.nF cf.tF :=
  ⟨fun h => h.eq_supersymmetricColorFactors, fun h => by
    rw [h]
    exact isSupersymmetric_supersymmetricColorFactors cf.nF cf.tF⟩

/-- When the flavors contribute `2 n_f T_F = C_A`, as at the supersymmetric point, the one-loop
beta-function coefficient is `β₀ = 3 C_A`, that of `𝒩 = 1` super-Yang–Mills theory. The
fundamental Casimir `C_F` does not enter `β₀`. -/
lemma beta0_eq_three_mul_cA_of_two_mul_nF_mul_tF_eq_cA {cf : ColorFactors}
    (h : 2 * cf.nF * cf.tF = cf.cA) :
    beta0 cf = 3 * cf.cA := by
  rw [beta0, ← h]
  ring

/-- One-loop beta-function coefficient of an `SU(Nc)` color-factor model:
`β₀ = (11/3) Nc - (2/3) nF`. -/
lemma beta0_suNColorFactors (nC nF : ℝ) :
    beta0 (suNColorFactors nC nF) = (11 / 3) * nC - (2 / 3) * nF := by
  simp only [beta0, suNColorFactors]
  ring

/-- One-loop asymptotic freedom of an `SU(Nc)` gauge theory in the active-flavor window
`2 nF < 11 Nc`. For `Nc = 3` this is the familiar `nF < 16.5`. -/
lemma isAsymptoticallyFree_suNColorFactors (nC nF : ℝ) (h : 2 * nF < 11 * nC) :
    IsAsymptoticallyFree (suNColorFactors nC nF) := by
  change (0 : ℝ) < beta0 (suNColorFactors nC nF)
  rw [beta0_suNColorFactors]
  linarith

/-- Three-color QCD is one-loop asymptotically free for fewer than `16.5` active flavors. -/
lemma isAsymptoticallyFree_qcd (nF : ℝ) (h : 2 * nF < 33) :
    IsAsymptoticallyFree (suNColorFactors 3 nF) := by
  refine isAsymptoticallyFree_suNColorFactors 3 nF ?_
  linarith

-- A `RunningCouplingAssumptions` bundle used to sit here. It had no dependent declaration
-- anywhere in the repository, and its two fields did not survive inspection: the first,
-- `lambdaQCD2_pos : 0 < (1 : ℝ)`, is a theorem of arithmetic that mentions no parameter of
-- the structure (the intended `0 < Λ²` cannot be stated, since `Λ²` is not a parameter, and
-- `oneLoopAlphaS` regularizes the scale as `|Λ²| + 1` so needs no such hypothesis anyway).
-- The second field was exactly `IsAsymptoticallyFree cf`, which is a standalone definition
-- above and is usable directly. Nothing that was asserted has been lost; the lemmas above
-- now discharge that condition for the `SU(Nc)` and QCD color-factor models.

/-- One-loop running-coupling proxy for interfaces.
The denominator regularization keeps the map total at all inputs while retaining
qualitative dependence on `log(Q2 / Λ^2)`. -/
def oneLoopAlphaS (cf : ColorFactors) (Q2 lambdaQCD2 : ℝ) : ℝ :=
  (4 * Real.pi) /
    (|beta0 cf| * (|Real.log (Q2 / (|lambdaQCD2| + 1))| + 1))

/-- Positivity/nonnegativity interface for one-loop running coupling proxy. -/
lemma oneLoopAlphaS_nonneg (cf : ColorFactors) (Q2 lambdaQCD2 : ℝ) :
    0 ≤ oneLoopAlphaS cf Q2 lambdaQCD2 := by
  unfold oneLoopAlphaS
  positivity

/-- Monotone perturbative-order profile used for truncation bookkeeping. -/
inductive PerturbativeOrder where
  | LO
  | NLO
  | NNLO

/-- Coefficient-function truncation order metadata. -/
structure CoefficientProfile : Type where
  /-- Perturbative order at which the coefficient function is truncated. -/
  order : PerturbativeOrder
  /-- The truncated coefficient function. -/
  value : ℝ → ℝ

/-- Practical sufficient criterion for asymptotic freedom in a color-factor basis. -/
lemma asymptoticFreedom_of_beta0_pos
    (cf : ColorFactors)
    (h : 0 < beta0 cf) :
    IsAsymptoticallyFree cf :=
  h

end QCD
end QFT
end EpsilonEridani
