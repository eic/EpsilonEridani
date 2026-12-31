/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.QCD.SU2Generators
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.CouplingFlow
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Representation
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# One-loop coefficients of the electroweak gauge couplings

The coefficients of `couplingBeta` are ordered as hypercharge and weak isospin. In the
convention `daᵢ/dt = -bᵢ aᵢ²` with `t = log (μ²/μ₀²)`, the gauge and fermion terms are
`(11/3) C_A - (2/3) ∑ T(R)`, summed over Weyl multiplets. The trace counts both chiralities
with the same sign. Colour gives a spectator multiplicity for both factors, and weak
isospin gives a further multiplicity for hypercharge.

`GenerationAssignments.oneLoopCoefficients` uses `QCD.beta0`, which counts Dirac fermions,
with half the Weyl multiplicity. For `U(1)` we express the multiplicity in units of the
trace index of a unit charge. For `SU(2)` we count only doublets. The group factors come
from `QCD.RepresentationColor.u1NormalizedData` and `QCD.RepresentationColor.su2NormalizedData`.
This is a computation from the universal one-loop formula and the representation content.
It does not evaluate loop integrals.

The scalar term is a separate input. For one complex Higgs doublet we assume the value
`higgsDoubletOneLoopCoefficients`. With this input, three Standard Model generations
give `(-41/6, 19/6)`. In fact anomaly cancellation and `YL² = 1` suffice to fix this pair
even before distinguishing the two quark singlets. The resulting mixing-angle equation
uses the same `emA4` as the general coupling flow.

## References

* M. E. Machacek and M. T. Vaughn, *Two-loop renormalization group equations in a general
  quantum field theory (I)*, Nucl. Phys. B 222 (1983) 83, for the gauge, Weyl and complex
  scalar terms in the one-loop formula.
* Particle Data Group, *Electroweak model and constraints on new physics*, for the
  hypercharge convention `Q = T³ + Y/2`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

open EpsilonEridani.QFT.QCD QCD.RepresentationColor

/-- Expected scalar contribution to `(b₁, b₂)` from one complex Higgs doublet.
In the Machacek–Vaughn formula the complex scalar multiplier is `-1/3`. Both indices
are `1/2`, since the doublet has two components with `Y/2 = 1/2` and the weak generators
are `σᵃ/2`. Identifying the scalar input with this pair is a hypothesis. -/
def higgsDoubletOneLoopCoefficients : ℝ × ℝ := (-1 / 6, -1 / 6)

theorem higgsDoubletOneLoopCoefficients_def :
    higgsDoubletOneLoopCoefficients = (-1 / 6, -1 / 6) := (rfl)

namespace GenerationAssignments

variable (a : GenerationAssignments)

/-- Sum of the `U(1)` trace indices over the Weyl fields of one generation.
The charge in the abelian generator is `Y/2` in the convention `Q = T³ + Y/2`. -/
def hyperchargeIndex : ℝ :=
  (a.multiplets.map fun m =>
    (m.colorDim : ℝ) * m.isospinDim *
      (colorInvariantsOf (u1NormalizedData (m.Y / 2))).tF).sum

theorem hyperchargeIndex_def :
    a.hyperchargeIndex = (a.multiplets.map fun m =>
      (m.colorDim : ℝ) * m.isospinDim *
        (colorInvariantsOf (u1NormalizedData (m.Y / 2))).tF).sum := (rfl)

/-- The hypercharge index as a quadratic form in the five hypercharges. -/
theorem hyperchargeIndex_eq :
    a.hyperchargeIndex =
      (6 * (a.YQ : ℝ) ^ 2 + 3 * (a.Yu : ℝ) ^ 2 + 3 * (a.Yd : ℝ) ^ 2 +
        2 * (a.YL : ℝ) ^ 2 + (a.Ye : ℝ) ^ 2) / 4 := by
  simp [hyperchargeIndex_def, u1NormalizedData_colorInvariants]
  ring

/-- Rescaling hypercharge rescales the abelian trace index quadratically. -/
@[simp]
theorem hyperchargeIndex_smul (q : ℚ) :
    (q • a).hyperchargeIndex = (q : ℝ) ^ 2 * a.hyperchargeIndex := by
  simp [hyperchargeIndex_eq]
  ring

/-- Interchanging the two quark singlets leaves the abelian index unchanged. -/
@[simp]
theorem hyperchargeIndex_swapQuarkSinglets :
    a.swapQuarkSinglets.hyperchargeIndex = a.hyperchargeIndex := by
  simp [hyperchargeIndex_eq]
  ring

/-- One Standard Model generation contributes `10/3` in the `Y/2` normalisation. -/
@[simp]
theorem hyperchargeIndex_standardModel : standardModel.hyperchargeIndex = 10 / 3 := by
  norm_num [hyperchargeIndex_eq]

variable {a} in
/-- In an anomaly-free generation, a nonzero lepton-doublet hypercharge fixes the
entire abelian index. The exceptional family `(0, t, -t, 0, 0)` has `YL = 0`. -/
theorem IsAnomalyFree.hyperchargeIndex_eq (ha : a.IsAnomalyFree) (hL : a.YL ≠ 0) :
    a.hyperchargeIndex = (a.YL : ℝ) ^ 2 * (10 / 3) := by
  obtain ⟨q, rfl | rfl⟩ | ⟨t, rfl⟩ :=
    (isAnomalyFree_iff_exists_eq_smul_standardModel_or_swapQuarkSinglets_or_mk_zero_neg a).mp ha
  · simp
  · simp
  · exact (hL rfl).elim

/-- Number of Weyl doublets in a generation, counting each colour separately. -/
def weakDoubletCount : ℕ :=
  ((a.multiplets.filter (·.isospinDim = 2)).map Multiplet.colorDim).sum

theorem weakDoubletCount_def :
    a.weakDoubletCount =
      ((a.multiplets.filter (·.isospinDim = 2)).map Multiplet.colorDim).sum := (rfl)

/-- Three quark colours and one lepton give four doublets for any hypercharges. -/
@[simp]
theorem weakDoubletCount_eq : a.weakDoubletCount = 4 := by
  norm_num [weakDoubletCount_def]

/-- One-loop coefficients `(b₁, b₂)` for `n` copies of a generation with additional scalar
contribution `scalar`. Each gauge sector enters once. The fermion counts in `beta0` are
Dirac equivalents, in units of charge one for `U(1)` and of a doublet for `SU(2)`. -/
def oneLoopCoefficients (n : ℕ) (scalar : ℝ × ℝ) : ℝ × ℝ :=
  (beta0 (colorFactorsOfData (u1NormalizedData 1) (n * a.hyperchargeIndex / 2)),
    beta0 (colorFactorsOfData su2NormalizedData (n * (a.weakDoubletCount : ℝ) / 2))) + scalar

theorem oneLoopCoefficients_def (n : ℕ) (scalar : ℝ × ℝ) :
    a.oneLoopCoefficients n scalar =
      (beta0 (colorFactorsOfData (u1NormalizedData 1) (n * a.hyperchargeIndex / 2)),
        beta0 (colorFactorsOfData su2NormalizedData (n * (a.weakDoubletCount : ℝ) / 2))) +
        scalar := (rfl)

/-- The abelian gauge term vanishes. The weak gauge term is `22/3` and each generation
subtracts `4/3` from it, independently of the hypercharges. -/
theorem oneLoopCoefficients_eq (n : ℕ) (scalar : ℝ × ℝ) :
    a.oneLoopCoefficients n scalar =
      (-(2 / 3) * n * a.hyperchargeIndex + scalar.1, 22 / 3 - 4 / 3 * n + scalar.2) := by
  rw [oneLoopCoefficients_def, weakDoubletCount_eq]
  simp only [colorFactorsOfData, u1NormalizedData_colorInvariants,
    su2NormalizedData_colorInvariants, beta0, ColorInvariants.toColorFactors]
  ext <;> simp <;> ring

/-- Interchanging the two quark singlets leaves both one-loop coefficients unchanged. -/
@[simp]
theorem oneLoopCoefficients_swapQuarkSinglets (n : ℕ) (scalar : ℝ × ℝ) :
    a.swapQuarkSinglets.oneLoopCoefficients n scalar = a.oneLoopCoefficients n scalar := by
  simp only [oneLoopCoefficients_eq, hyperchargeIndex_swapQuarkSinglets]

variable {a} in
/-- For an anomaly-free generation with nonzero lepton-doublet hypercharge, the abelian
fermion term scales with `YL²` and the weak fermion term is independent of `YL`. -/
theorem IsAnomalyFree.oneLoopCoefficients_eq (ha : a.IsAnomalyFree) (hL : a.YL ≠ 0)
    (n : ℕ) (scalar : ℝ × ℝ) :
    a.oneLoopCoefficients n scalar =
      (-(20 / 9) * (a.YL : ℝ) ^ 2 * n + scalar.1, 22 / 3 - 4 / 3 * n + scalar.2) := by
  rw [GenerationAssignments.oneLoopCoefficients_eq, ha.hyperchargeIndex_eq hL]
  congr 1
  ring

/-- With Standard Model hypercharges the fermion terms per generation are
`-20/9` for hypercharge and `-4/3` for weak isospin. -/
@[simp]
theorem oneLoopCoefficients_standardModel (n : ℕ) (scalar : ℝ × ℝ) :
    standardModel.oneLoopCoefficients n scalar =
      (-(20 / 9) * n + scalar.1, 22 / 3 - 4 / 3 * n + scalar.2) := by
  simpa using isAnomalyFree_standardModel.oneLoopCoefficients_eq (by simp) n scalar

variable {a} in
/-- Anomaly cancellation with `YL² = 1` fixes the coefficients for three copies of the
generation, assuming the scalar-loop contribution of one Higgs doublet. -/
theorem IsAnomalyFree.oneLoopCoefficients_three (ha : a.IsAnomalyFree)
    (hL : (a.YL : ℝ) ^ 2 = 1) :
    a.oneLoopCoefficients 3 higgsDoubletOneLoopCoefficients = (-41 / 6, 19 / 6) := by
  have hne : a.YL ≠ 0 := by
    intro h
    simp [h] at hL
  rw [ha.oneLoopCoefficients_eq hne, hL]
  norm_num [higgsDoubletOneLoopCoefficients_def]

end GenerationAssignments

/-- Consider a coupling flow for three copies of an anomaly-free generation with `YL² = 1`,
assuming the scalar term of one Higgs doublet. Along a solution at any `t ∈ S` where the
couplings do not sum to zero, `s = sin² θ_W` satisfies `ds/dt = a_em (19 + 22 s) / 6` within `S`. -/
theorem IsCouplingFlowSolution.hasDerivWithinAt_couplingSin2ThetaW_of_isAnomalyFree
    {a : GenerationAssignments} {S : Set ℝ} {f : ℝ → ℝ × ℝ} {t : ℝ}
    (hf : IsCouplingFlowSolution (a.oneLoopCoefficients 3 higgsDoubletOneLoopCoefficients).1
      (a.oneLoopCoefficients 3 higgsDoubletOneLoopCoefficients).2 S f)
    (ha : a.IsAnomalyFree) (hL : (a.YL : ℝ) ^ 2 = 1)
    (ht : t ∈ S) (hne : (f t).1 + (f t).2 ≠ 0) :
    HasDerivWithinAt (fun u => couplingSin2ThetaW (f u))
      (emA4 (f t) * (19 + 22 * couplingSin2ThetaW (f t)) / 6) S t := by
  rw [ha.oneLoopCoefficients_three hL] at hf
  refine (hf.hasDerivWithinAt_couplingSin2ThetaW ht hne).congr_deriv ?_
  ring

end EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak
